# Guruswami–Rudra: folded Reed–Solomon codes achieve list-decoding capacity

There are
functions $s : \mathbb{R} \to \mathbb{N}$ and $a, b, c : \mathbb{R} \to \mathbb{R}$ such that,
as $\varepsilon \to 0^+$, $s(\varepsilon) = \Theta(1/\varepsilon^2)$,
$a(\varepsilon) = O(1/\varepsilon)$, $b(\varepsilon) = O(1/\varepsilon)$ and
$c(\varepsilon) = O(1/\varepsilon^2)$, with the following property. Let $\varepsilon > 0$ and
$0 < R < 1$ be real numbers, and write $s$ for $s(\varepsilon)$. Then there are, for each
$i \in \mathbb{N}$, a finite field $F_i$ with a bijection
$e_i : F_i \to \{0, \dots, |F_i| - 1\}$, natural numbers $n_i$ and $k_i$, and nonzero elements
$\gamma_i$ and $\alpha_{i,0}, \dots, \alpha_{i,n_i - 1}$ of $F_i$, where $n_i \to \infty$ as
$i \to \infty$, and a function $\mathrm{dec}$ computed by one multi-stack Turing machine with a
time bound $T : \mathbb{N} \to \mathbb{N}$, such that for every $i$ the folded Reed–Solomon code
$C_i = \mathrm{FRS}^{(s)}_{k_i}(\gamma_i, \alpha_i) \subseteq (F_i^{s})^{n_i}$ of the polynomials
of degree less than $k_i$ satisfies:

* its rate is at least $R$, that is, $R \le \dim_{F_i} C_i / (n_i s)$;
* its alphabet $F_i^{s}$ has at most $n_i^{c(\varepsilon)}$ symbols;
* for every received word $y \in (F_i^{s})^{n_i}$, the list $\mathrm{dec}(i, \langle y \rangle)$
  contains $\langle x \rangle$ for every codeword $x \in C_i$ with
  $\Delta(y, x) \le (1 - R - \varepsilon)\, n_i$, has as entries only words $\langle x \rangle$
  with $x \in C_i$, and has at most $n_i^{b(\varepsilon)}$ entries, and
  $T(\ell) \le n_i^{a(\varepsilon)}$, where $\ell$ is the length of the encoding of the input
  $(i, \langle y \rangle)$.

Here $\langle y \rangle$ is the list of the $n_i$ blocks of $y$, each written as the list of the
numbers that $e_i$ gives its $s$ entries, and $\Delta(y, x)$ is the number of blocks in which
$y$ and $x$ differ. Powers with real exponents are real powers. As $x / 0 = 0$, the rate bound
forces $n_i s > 0$, so if $1 - R - \varepsilon < 0$, no codeword meets the distance bound. The
machine, a multi-stack Turing machine in Mathlib's model of computation within a time bound,
halts on every input $u$ within $T(\ell)$ steps, where $\ell$ is the length of the encoding of
$u$, with the encoding of $\mathrm{dec}(u)$ as its output. Inputs and outputs are bit strings in
the library's canonical encoding: a natural number in binary, a pair as the self-delimited
encoding of its first component followed by the encoding of its second, and a list as the
concatenation of the self-delimited encodings of its entries.

Theorem 4.4 of the source (arXiv:cs/0511072v2) states the running time and the list size as
$(N/\varepsilon^2)^{O(\varepsilon^{-1}\log(1/R))}$, with exponents that depend on $R$, and the
alphabet size as $(N/\varepsilon^2)^{O(1/\varepsilon^2)}$, for block length $N$; its proof takes
the folding parameter $O(1/\varepsilon^2)$. The source's Theorem 4.3 gives, for every
$0 < \delta \le 1$, integer $t \ge 1$ and $0 < R < 1$, folded Reed–Solomon codes with folding
parameter $m = O(t/\delta)$ and rate at least $R$, list decoded from a
$1 - (1 + \delta) R^{t/(t+1)}$ fraction of errors in time $(Nm)^{O(t)}$, with lists of size at
most $(Nm)^{O(t)}$, over alphabets of size $(Nm)^{O(m)}$. Since
$R^{t/(t+1)} \le R + 1/(t + 1)$ for $0 < R < 1$, the choice $t = \lceil 2/\varepsilon \rceil$ and
$\delta = \min(1, \varepsilon/2)$, which does not depend on $R$, reaches the fraction
$1 - R - \varepsilon$ with $m = O(1/\varepsilon^2)$, running time and list size
$(Nm)^{O(1/\varepsilon)}$ and alphabet size $(Nm)^{O(1/\varepsilon^2)}$, with constants that do
not depend on $R$ (derived here). Neither theorem states a lower bound on the folding parameter,
and the source bounds the running time of its decoding algorithm, not of a machine in the model
and encoding above: the exact statement above remains to be proved.

## See also

- [Guruswami–Sudan list decoding](../../list-decoding-bounds/list-decoding/exists-interpolant-dvd.md)
- [List-decoding capacity, achievability](../../list-decoding-bounds/list-decoding/exists-encoding-list-decodable.md)

## Sources

- [Venkatesan Guruswami, Atri Rudra, *Explicit codes achieving list decoding capacity: error-correction with optimal redundancy*, arXiv:cs/0511072v2, version of 8 October 2007](<https://arxiv.org/abs/cs/0511072v2>) (Theorem 4.4: codes of rate at least $R$ list decoded from a $1 - R - \varepsilon$ fraction of errors, with the bounds recalled above; Theorem 4.3: the folded codes and bounds recalled above, which its proof instantiates and from which the choice of parameters above is derived). Journal version: [IEEE Transactions on Information Theory 54(1) (2008)](<https://doi.org/10.1109/TIT.2007.911222>) (not read; unverified). Preliminary version: [Venkatesan Guruswami, Atri Rudra, *Explicit capacity-achieving list-decodable codes*, Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC 2006), pp. 1–10](<https://doi.org/10.1145/1132516.1132518>) (not read; unverified).
