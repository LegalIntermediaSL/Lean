(function () {
  'use strict';

  function squareModel(n, includeNext) {
    if (!Number.isInteger(n) || n < 0 || n > 12) throw new RangeError('n debe estar entre 0 y 12');
    const side = n + (includeNext ? 1 : 0);
    const cells = [];
    for (let row = 0; row < side; row++) {
      for (let col = 0; col < side; col++) {
        cells.push({ row, col, isNew: row >= n || col >= n, layer: Math.max(row, col) + 1 });
      }
    }
    return { n, side, cells, previous: n * n, odd: 2 * n + 1, total: side * side };
  }

  // The arithmetic model can be checked independently from the page.
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = { squareModel };
    return;
  }

  const data = globalThis.LeanProofData;
  const byId = id => document.getElementById(id);
  let currentStep = 0;
  const svgNS = 'http://www.w3.org/2000/svg';
  function svgElement(tag, attributes, text) {
    const element = document.createElementNS(svgNS, tag);
    Object.entries(attributes).forEach(([name, value]) => element.setAttribute(name, value));
    if (text !== undefined) element.textContent = text;
    return element;
  }

  function renderSquare() {
    const n = Number(byId('size').value);
    const next = byId('next-layer').checked;
    const model = squareModel(n, next);
    byId('size-value').value = String(n);
    byId('square-label').textContent = `${model.side} × ${model.side} = ${model.total} celdas`;
    byId('square-description').textContent = next
      ? `Un cuadrado de ${n} por ${n}, con ${model.previous} celdas. La capa nueva tiene ${model.odd} celdas: ${n} de una columna y ${n + 1} de una fila. En total, ${model.total}.`
      : `Cuadrado de ${n} por ${n}: ${model.total} celdas. La siguiente capa está oculta.`;
    const svg = byId('square');
    svg.querySelectorAll('.generated').forEach(element => element.remove());
    const group = svgElement('g', { class: 'generated', 'aria-hidden': 'true' });
    if (!model.side) {
      group.append(svgElement('text', { x: 240, y: 210, 'text-anchor': 'middle', fill: '#5e6975', 'font-size': 20 }, '0 celdas · suma vacía'));
    } else {
      const unit = Math.min(54, 340 / model.side);
      const left = (480 - unit * model.side) / 2;
      const top = (400 - unit * model.side) / 2;
      for (const cell of model.cells) {
        group.append(svgElement('rect', {
          x: left + cell.col * unit + 2, y: top + cell.row * unit + 2,
          width: unit - 4, height: unit - 4, rx: Math.min(4, unit / 8),
          fill: cell.isNew ? '#e5a56a' : '#7562ba',
          opacity: cell.isNew ? 1 : .55 + .4 * cell.layer / Math.max(1, n),
          stroke: cell.isNew ? '#744722' : 'none',
          'stroke-dasharray': cell.isNew ? '3 2' : 'none',
        }));
      }
      group.append(svgElement('text', { x: 240, y: top + unit * model.side + 30, 'text-anchor': 'middle', fill: '#5e6975', 'font-size': 15 }, `Lado ${model.side} · ${model.total} celdas`));
    }
    svg.append(group);
    const arithmetic = byId('arithmetic');
    arithmetic.replaceChildren(document.createTextNode(next ? `${model.previous} + ${model.odd} = ${model.total}` : `${model.previous} = ${n}²`));
    const formula = document.createElement('small');
    formula.textContent = next ? `${n}² + (2 × ${n} + 1) = (${n} + 1)²` : `sumaImpares ${n} = ${n} × ${n}`;
    arithmetic.append(formula);
    byId('layer-explanation').textContent = next
      ? `La columna añade ${n} celdas y la fila ${n + 1}, incluida la esquina: ${n} + ${n + 1} = ${model.odd}.`
      : 'Activa la siguiente capa para ver cómo se pasa de n a n + 1.';
    byId('add-layer').disabled = n === 12;
  }

  function showView(name) {
    if (!['geometria', 'prueba', 'tecnicas'].includes(name)) return;
    document.querySelectorAll('.view').forEach(view => { view.hidden = view.id !== name; });
    document.querySelectorAll('[data-view]').forEach(button => button.setAttribute('aria-pressed', String(button.dataset.view === name)));
  }

  function renderStep(index) {
    currentStep = Math.max(0, Math.min(data.steps.length - 1, index));
    const step = data.steps[currentStep];
    byId('step-position').textContent = `PASO ${currentStep + 1} DE ${data.steps.length}`;
    byId('step-title').textContent = step.title;
    byId('step-explanation').textContent = step.explanation;
    byId('proof-state').textContent = step.state || 'Sin metas pendientes.';
    byId('state-status').textContent = step.state ? 'Meta abierta' : 'Prueba completada';
    byId('proof-code').textContent = step.code;
    byId('step-technique').textContent = step.technique;
    byId('previous-step').disabled = currentStep === 0;
    byId('next-step').disabled = currentStep === data.steps.length - 1;
    document.querySelectorAll('[data-step-index]').forEach(button => {
      if (Number(button.dataset.stepIndex) === currentStep) button.setAttribute('aria-current', 'step');
      else button.removeAttribute('aria-current');
    });
  }

  data.steps.forEach((step, index) => {
    const button = document.createElement('button');
    button.type = 'button';
    button.dataset.stepIndex = index;
    const number = document.createElement('span');
    number.textContent = String(index + 1).padStart(2, '0');
    button.append(number, document.createTextNode(step.title));
    button.addEventListener('click', () => renderStep(index));
    byId('steps').append(button);
  });
  document.querySelectorAll('[data-view]').forEach(button => button.addEventListener('click', () => showView(button.dataset.view)));
  document.querySelectorAll('[data-open]').forEach(button => button.addEventListener('click', () => showView(button.dataset.open)));
  document.querySelectorAll('[data-step]').forEach(button => button.addEventListener('click', () => {
    renderStep(data.steps.findIndex(step => step.id === button.dataset.step));
    showView('prueba');
    byId('proof-title').scrollIntoView({ block: 'start' });
  }));
  byId('size').addEventListener('input', renderSquare);
  byId('next-layer').addEventListener('change', renderSquare);
  byId('add-layer').addEventListener('click', () => {
    byId('size').value = String(Math.min(12, Number(byId('size').value) + 1));
    renderSquare();
  });
  byId('previous-step').addEventListener('click', () => renderStep(currentStep - 1));
  byId('next-step').addEventListener('click', () => renderStep(currentStep + 1));
  byId('full-source').textContent = data.source;
  byId('trace-origin').textContent = 'Estados capturados de SumaImparesTraza.lean, que reconstruye la prueba original. Compilador: ' + data.compiler;

  const questions = [
    { question: '¿Qué permite usar la hipótesis ih en el caso sucesor?',
      options: ['El resultado para k.', 'El resultado para k + 1 sin más pasos.', 'Solo ejemplos con números concretos.'], correct: 0,
      explanation: 'ih afirma sumaImpares k = k * k. Todavía debemos añadir el siguiente impar y demostrar el caso k + 1.' },
    { question: '¿Por qué rfl basta para sumaImpares 0 = 0 * 0?',
      options: ['Porque probamos varios casos.', 'Porque ambos lados se reducen a cero por definición.', 'Porque rfl demuestra cualquier igualdad numérica.'], correct: 1,
      explanation: 'rfl usa igualdad por definición. Aquí la suma vacía y el producto 0 * 0 se reducen al mismo término.' },
    { question: '¿Qué demuestra el dibujo para n = 4?',
      options: ['El teorema para todos los naturales.', 'Que ya no necesitamos el caso cero.', 'Una instancia geométrica; la inducción cubre todos los naturales.'], correct: 2,
      explanation: 'Un dibujo finito ilustra el patrón. La prueba formal combina el caso cero y el paso general de k a k + 1.' },
  ];
  questions.forEach((question, index) => {
    const form = document.createElement('form');
    const fieldset = document.createElement('fieldset');
    const legend = document.createElement('legend');
    legend.textContent = question.question;
    fieldset.append(legend);
    question.options.forEach((option, choice) => {
      const label = document.createElement('label');
      const input = document.createElement('input');
      input.type = 'radio'; input.name = `question-${index}`; input.value = String(choice);
      label.append(input, document.createTextNode(option)); fieldset.append(label);
    });
    const submit = document.createElement('button'); submit.type = 'submit'; submit.textContent = 'Comprobar respuesta';
    const feedback = document.createElement('p'); feedback.className = 'quiz-feedback'; feedback.setAttribute('aria-live', 'polite');
    form.append(fieldset, submit, feedback);
    form.addEventListener('submit', event => {
      event.preventDefault();
      const selected = form.querySelector('input:checked');
      if (!selected) { feedback.textContent = 'Selecciona una respuesta antes de comprobarla.'; delete feedback.dataset.correct; return; }
      const correct = Number(selected.value) === question.correct;
      feedback.dataset.correct = String(correct);
      feedback.textContent = (correct ? 'Correcto. ' : 'Revisa la idea. ') + question.explanation;
    });
    byId('questions').append(form);
  });
  renderSquare(); renderStep(0);
})();
