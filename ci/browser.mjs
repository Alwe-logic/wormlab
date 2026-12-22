import { chromium } from 'playwright';
const url = process.argv[2], tag = process.argv[3];
const b = await chromium.launch();
const cases = [
  ['explore', 'ω^2 + ω'], ['explore', 'ε_0 + 90000'], ['explore', 'φ(2, 0) + 90000'], ['explore', 'φ(ω, 0)'],
  ['worm', '2 0 2'], ['bracket', '()(())'], ['bracket', '((()))'], ['bracket', '()'.repeat(200) + '(((((())))))'],
];
let n = 0, bad = 0;
for (const [kind, text] of cases) {
  const p = await b.newPage(); const errs = [];
  p.on('pageerror', (e) => errs.push(e.message)); p.on('console', (m) => m.type() === 'error' && errs.push(m.text()));
  p.on('crash', () => errs.push('PAGE CRASH'));
  const t = Date.now(); let out;
  try {
    await p.goto(url + (kind === 'explore' ? '#ordinal' : '#battle')); await p.waitForTimeout(1500);
    if (kind === 'explore') {
      await p.fill('#x-input', text); await p.click('#x-run');
      await p.waitForFunction(() => document.querySelector('#x-out .verdict') || document.querySelector('#x-status.error, #x-status.err'), null, { timeout: 60000 });
      out = await p.evaluate(() => (document.querySelector('#x-out .verdict')?.textContent ?? '') + ' | ' + document.querySelector('#x-status').textContent);
    } else {
      await p.selectOption('#b-kind', kind); await p.fill('#b-input', text); await p.fill('#b-limit', '2000'); await p.click('#b-run');
      await p.waitForFunction(() => /ステップ|steps/.test(document.querySelector('#b-status').textContent) || /err/.test(document.querySelector('#b-status').className), null, { timeout: 60000 });
      out = await p.evaluate(() => document.querySelector('#b-status').textContent);
    }
  } catch (e) {
    out = 'FAIL ' + e.message.split('\n')[0] + ' | ' + (await p.evaluate(() => document.querySelector('#x-status')?.textContent + ' / ' + document.querySelector('#b-status')?.textContent).catch(() => 'page gone'));
    bad++;
  }
  if (errs.length) bad++;
  const name = text.length > 40 ? text.slice(0, 10) + '…(' + text.length + '文字)' : text;
  console.log(`::notice title=${tag} ${++n}::${kind} ${name} → ${out.slice(0, 160)} [${Date.now() - t}ms]${errs.length ? ' ERR ' + errs[0].slice(0, 160) : ''}`);
  await p.close();
}
await b.close();
console.log(`::notice title=${tag} まとめ::失敗 ${bad} / ${cases.length}`);
