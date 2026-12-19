# Quasipolynomial universal trees

For all positive integers $n$ and $h$ there is a [tree](tree.md) of [height](has-height.md) $h$ that is $(n, h)$-[universal](universal-trees.md) and has size $f(n, h)$, where $f(n, 0) = 1$ for $n \ge 1$,
$f(0, h) = 0$ for $h \ge 1$ (the value of an empty side in the recurrence, not a tree), and
$f(n, h) = f(n, h - 1) + f(\lfloor n/2 \rfloor, h) + f(n - 1 - \lfloor n/2 \rfloor, h)$ for $n, h \ge 1$. Moreover, with $k = \lfloor \log_2 n \rfloor$,

$$f(n, h) \le n \binom{h - 1 + k}{k} \le n\, h^{k} \qquad \text{and} \qquad n \binom{h - 1 + k}{k} \le n^2\, 2^{h - 1};$$

the bound $n h^{k}$ is quasipolynomial in $n$ and $h$, and $n^2 2^{h-1}$ is polynomial in $n$ when $h = O(\log n)$.

## Sources

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, doi:10.1017/9781009500678 (numbering of the version arXiv:2305.10546v2, 2025), Chapter 2 (J. Fearnley and N. Fijalkow, "Parity games"): Theorem 2.7 and its proof (pp. 83–84), and the bibliographic references of Chapter 2, which credit the succinct progress measures to Jurdziński and Lazić. The source bounds $n \binom{h - 1 + k}{k}$ by $n^{2.45 + \log_2(1 + (h - 1)/\log_2 n)}$, which it calls quasipolynomial in $n$ and $h$, and polynomial if $h = O(\log_2 n)$; the bounds $n h^{k}$ and $n^2 2^{h-1}$ are derived here.
- M. Jurdziński and R. Lazić, "Succinct progress measures for solving parity games", *Proceedings of the 32nd IEEE LICS*, 2017, arXiv:1702.05051v3: Sections 2 and 3 (ordered tree codings and the succinct tree coding result), Lemma 1 (Section 2, p. 5) and Lemma 6, item 5 (Section 4.2, p. 12).
