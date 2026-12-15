// Numerical illustration of KerrPole.T and KerrPole.N in the Lean formalization.
(() => {
  const figure = document.getElementById('kerr-curve');
  const spin = document.getElementById('kerr-spin');
  const edge = u => u ** 2 * (1 - u) * (1 - 3 * u);
  const critical = (3 - Math.sqrt(3)) / 6;

  function root(f, left, right) {
    const positiveLeft = f(left) > 0;
    for (let i = 0; i < 55; i++) {
      const mid = (left + right) / 2;
      if ((f(mid) > 0) === positiveLeft) left = mid;
      else right = mid;
    }
    return (left + right) / 2;
  }

  function draw() {
    const fraction = spin.valueAsNumber / 100;
    const q = fraction ** 2 * edge(critical);
    const start = root(u => edge(u) - q, 0, critical);
    const end = root(u => edge(u) - q, critical, 1 / 3);
    const w = u => q / (u ** 2 * (1 - u));
    const temperature = u => (1 - 3 * u - w(u)) / Math.sqrt(u * (1 + w(u)));
    const peak = root(u => (3 - 4 * u) / (1 - u) * w(u) ** 2
      + 6 * (1 - 2 * u) * w(u) - (1 + 3 * u), start, end);
    const max = temperature(peak);
    const x = u => 25 + 430 * 3 * u;
    const y = u => 190 - 132 * temperature(u) / max;

    function plot(id, from, to) {
      const points = Array.from({length: 161}, (_, i) => {
        const u = from + (to - from) * i / 160;
        return x(u).toFixed(2) + ',' + y(u).toFixed(2);
      });
      document.getElementById(id).setAttribute('d', 'M' + points.join(' L'));
    }
    plot('kerr-rising', start, peak);
    plot('kerr-falling', peak, end);
    document.getElementById('kerr-marker').setAttribute('d', 'M' + x(peak) + ' 58 V190');
    document.getElementById('kerr-peak').setAttribute('cx', x(peak));
    const label = document.getElementById('kerr-peak-label');
    label.setAttribute('x', Math.max(80, x(peak)));
    label.textContent = 'Peak ' + max.toFixed(3);
    document.getElementById('kerr-spin-value').value = spin.value + '%';
    spin.setAttribute('aria-valuetext', spin.value + ' percent');
    document.getElementById('kerr-readout').textContent =
      'The peak occurs at u ≈ ' + peak.toFixed(4) + ', where 4πT/g ≈ ' + max.toFixed(3) + '.';
  }

  spin.addEventListener('input', draw);
  draw();
  figure.hidden = false;
})();
