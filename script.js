// --- 1. LÓGICA DE LA APLICACIÓN (UI) ---

document.addEventListener('DOMContentLoaded', () => {
    // Seleccionamos los elementos del DOM
    const numVarsSelect = document.getElementById('num-vars');
    const mintermsInput = document.getElementById('minterms-input');
    const simplifyButton = document.getElementById('simplify-button');
    const resultContainer = document.getElementById('result-container');

    // Asignamos el evento al botón
    simplifyButton.addEventListener('click', handleSimplify);

    function handleSimplify() {
        const numVars = parseInt(numVarsSelect.value);
        const mintermsStr = mintermsInput.value.trim();

        // Limpiamos el resultado anterior
        resultContainer.innerHTML = '';

        // --- Validación de Entrada ---
        if (mintermsStr === '') {
            showError("Por favor, introduce al menos un minterm.");
            return;
        }

        const minterms = mintermsStr.split(',')
            .map(s => parseInt(s.trim()))
            .filter(n => !isNaN(n)); // Filtramos valores no numéricos

        // Validamos que los minterms estén en el rango correcto
        const maxMinterm = Math.pow(2, numVars) - 1;
        const invalidMinterms = minterms.filter(m => m < 0 || m > maxMinterm);

        if (invalidMinterms.length > 0) {
            showError(`Los minterms [${invalidMinterms.join(', ')}] están fuera del rango para ${numVars} variables (0-${maxMinterm}).`);
            return;
        }
        
        // Si no hay minterms válidos
        if (minterms.length === 0) {
            showError("No se encontraron minterms válidos.");
            return;
        }

        // --- Ejecución del Algoritmo ---
        try {
            const result = simplify(minterms, numVars);
            showResult(result, numVars);
        } catch (e) {
            showError(`Ocurrió un error: ${e.message}`);
        }
    }

    function showError(message) {
        resultContainer.innerHTML = `<p class="error">${message}</p>`;
    }

    function showResult(simplifiedTerms, numVars) {
        if (!simplifiedTerms || simplifiedTerms.length === 0) {
            // Si la función está vacía (ej. Σm())
            showError("La función es 0 (cero).");
            return;
        }

        // Si la función es 1 (cubre todos los minterms posibles)
        if (simplifiedTerms.length === 1 && simplifiedTerms[0] === '-'.repeat(numVars)) {
            resultContainer.innerHTML = '<p>Resultado:</p><p class="final-expression">F = 1</p>';
            return;
        }

        const formattedExpression = formatExpression(simplifiedTerms, numVars);
        resultContainer.innerHTML = `<p>Resultado Simplificado:</p><p class="final-expression">F = ${formattedExpression}</p>`;
    }

    function formatExpression(terms, numVars) {
        const varNames = ['A', 'B', 'C', 'D', 'E', 'F'];
        const expression = terms.map(term => {
            let termStr = '';
            for (let i = 0; i < numVars; i++) {
                if (term[i] === '1') {
                    termStr += varNames[i];
                } else if (term[i] === '0') {
                    termStr += varNames[i] + "'";
                }
            }
            return termStr;
        }).join(' + ');

        return expression;
    }
});


// --- 2. LÓGICA DEL ALGORITMO (QUINE-MCCLUSKEY) ---

/**
 * Función principal que simplifica los minterms
 * @param {number[]} minterms - Array de minterms (ej. [1, 4, 5])
 * @param {number} numVars - Número de variables
 * @returns {string[]} - Array de términos simplificados (ej. ['01-1', '1--0'])
 */
function simplify(minterms, numVars) {
    // 0. Manejar caso de entrada vacía
    if (!minterms || minterms.length === 0) return [];
    
    // --- PASO 1: Generar Implicantes Primos ---
    
    // Convertir minterms a binario y agrupar por número de '1's
    let groups = Array(numVars + 1).fill(null).map(() => []);
    let mintermMap = {}; // Para rastrear minterms y sus términos binarios
    
    for (const m of minterms) {
        const bin = m.toString(2).padStart(numVars, '0');
        const ones = (bin.match(/1/g) || []).length;
        // Almacenamos el término con su minterm original y un flag de 'cubierto'
        const term = { bin: bin, minterms: [m], covered: false };
        groups[ones].push(term);
        mintermMap[m] = term;
    }

    let primeImplicants = [];
    let hasMerged = true;
    
    while (hasMerged) {
        hasMerged = false;
        let nextGroups = Array(numVars + 1).fill(null).map(() => []);
        
        for (let i = 0; i < groups.length - 1; i++) {
            for (const term1 of groups[i]) {
                for (const term2 of groups[i + 1]) {
                    const merged = mergeTerms(term1, term2, numVars);
                    if (merged) {
                        hasMerged = true;
                        term1.covered = true;
                        term2.covered = true;
                        
                        // Evitar duplicados en el siguiente grupo
                        if (!nextGroups[i].some(t => t.bin === merged.bin)) {
                            nextGroups[i].push(merged);
                        }
                    }
                }
            }
        }
        
        // Añadir términos no cubiertos a los implicantes primos
        for (const group of groups) {
            for (const term of group) {
                if (!term.covered) {
                    primeImplicants.push(term);
                }
            }
        }
        groups = nextGroups;
    }

    // --- PASO 2: Crear la Tabla de Implicantes Primos ---
    
    // Eliminar PIs duplicados
    primeImplicants = primeImplicants.filter((pi, index, self) =>
        index === self.findIndex(t => t.bin === pi.bin)
    );

    let chart = {}; // { minterm: [lista de PIs que lo cubren] }
    let piMap = {}; // { pi_bin: { term: PI, essential: false } }
    
    for (const pi of primeImplicants) {
        piMap[pi.bin] = { term: pi, essential: false };
        const coveredMinterms = getCoveredMinterms(pi.bin, numVars);
        for (const m of coveredMinterms) {
            if (minterms.includes(m)) {
                if (!chart[m]) chart[m] = [];
                chart[m].push(pi.bin);
            }
        }
    }

    // --- PASO 3: Encontrar la Cobertura Mínima ---
    
    let solution = [];
    let uncoveredMinterms = [...minterms];
    
    // 3a. Encontrar Implicantes Primos Esenciales (EPIs)
    let essentialPIs = findEssentialPIs(chart);
    while (essentialPIs.length > 0) {
        for (const piBin of essentialPIs) {
            if (!solution.includes(piBin)) {
                solution.push(piBin);
                piMap[piBin].essential = true;
                
                // Eliminar minterms cubiertos por este EPI
                const coveredByEPI = getCoveredMinterms(piBin, numVars);
                uncoveredMinterms = uncoveredMinterms.filter(m => {
                    if (coveredByEPI.includes(m)) {
                        delete chart[m]; // Eliminar columna de la tabla
                        return false;
                    }
                    return true;
                });
            }
        }
        essentialPIs = findEssentialPIs(chart);
    }
    
    // 3b. Manejar minterms restantes (Algoritmo de Petrick o Branching)
    // Usaremos un enfoque de "branching" recursivo simple
    
    if (uncoveredMinterms.length > 0) {
        const subSolution = solveChart(chart, piMap);
        solution.push(...subSolution);
    }
    
    // Eliminar duplicados de la solución final
    solution = [...new Set(solution)];
    
    return solution;
}

// --- Funciones Auxiliares del Algoritmo ---

/** Compara y fusiona dos términos si difieren en un solo bit */
function mergeTerms(term1, term2, numVars) {
    let diff = 0;
    let mergedBin = '';
    for (let i = 0; i < numVars; i++) {
        if (term1.bin[i] !== term2.bin[i]) {
            diff++;
            mergedBin += '-';
        } else {
            mergedBin += term1.bin[i];
        }
    }
    
    if (diff === 1) {
        return {
            bin: mergedBin,
            minterms: [...term1.minterms, ...term2.minterms],
            covered: false
        };
    }
    return null;
}

/** Devuelve los minterms (números) que un implicante (ej. '01-1') cubre */
function getCoveredMinterms(piBin, numVars) {
    const dashes = (piBin.match(/-/g) || []).length;
    if (dashes === 0) {
        return [parseInt(piBin, 2)];
    }
    
    let minterms = [];
    for (let i = 0; i < Math.pow(2, dashes); i++) {
        let tempBin = i.toString(2).padStart(dashes, '0');
        let currentMintermBin = piBin;
        let dashIndex = 0;
        
        for (let j = 0; j < numVars; j++) {
            if (currentMintermBin[j] === '-') {
                currentMintermBin = currentMintermBin.substring(0, j) + tempBin[dashIndex] + currentMintermBin.substring(j + 1);
                dashIndex++;
            }
        }
        minterms.push(parseInt(currentMintermBin, 2));
    }
    return minterms;
}

/** Encuentra PIs que son la *única* cobertura para algún minterm */
function findEssentialPIs(chart) {
    const essentialPIs = [];
    for (const minterm in chart) {
        if (chart[minterm].length === 1) {
            essentialPIs.push(chart[minterm][0]);
        }
    }
    return [...new Set(essentialPIs)]; // Devuelve únicos
}

/** Resuelve la tabla restante después de que los EPIs se han ido (Branching) */
function solveChart(chart, piMap) {
    // Si la tabla está vacía, la solución es vacía
    const remainingMinterms = Object.keys(chart);
    if (remainingMinterms.length === 0) {
        return [];
    }

    // Estrategia de "Branching": Elegir el primer minterm
    const mintermToCover = remainingMinterms[0];
    const coveringPIs = chart[mintermToCover];

    let bestSolution = null;

    // Prueba cada PI que cubre este minterm
    for (const piBin of coveringPIs) {
        let currentSolution = [piBin];
        
        // Crea una nueva "sub-tabla" sin los minterms cubiertos por este PI
        let subChart = {};
        const coveredByPI = getCoveredMinterms(piBin, piBin.length);
        
        for (const m in chart) {
            if (!coveredByPI.includes(parseInt(m))) {
                // Copia la columna, pero quita este PI de las opciones
                subChart[m] = chart[m].filter(p => p !== piBin);
            }
        }
        
        // Resuelve recursivamente
        currentSolution.push(...solveChart(subChart, piMap));
        
        // Mantén la solución más corta
        if (bestSolution === null || currentSolution.length < bestSolution.length) {
            bestSolution = currentSolution;
        }
    }
    
    return bestSolution || [];
}