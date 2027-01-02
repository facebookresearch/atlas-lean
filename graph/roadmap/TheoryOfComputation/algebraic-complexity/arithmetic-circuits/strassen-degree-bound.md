# Strassen's degree bound: $\Omega(n \log d)$ arithmetic circuit lower bound via Bézout's theorem

Any algebraic circuit over an algebraically closed field computing a polynomial map whose graph has high geometric degree requires logarithmically many non-scalar operations, giving classical $\Omega(n \log d)$ and $\Omega(n \log n)$ algebraic lower bounds.

**Theorem (Strassen, 1973).** Let $\mathbb{F}$ be an algebraically closed field (e.g., $\mathbb{C}$), let $f_1, \dots, f_m \in \mathbb{F}[x_1, \dots, x_n]$ be polynomials, and let $V = \{(x, f_1(x), \dots, f_m(x)) : x \in \mathbb{F}^n\} \subseteq \mathbb{F}^{n+m}$ be the graph of the polynomial map $f = (f_1, \dots, f_m)$. Calling a multiplication *non-scalar* when neither factor lies in $\mathbb{F}$ and a division *non-scalar* when its denominator does not lie in $\mathbb{F}$, if an arithmetic circuit over $\{+, -, \times, \div\}$ computes $f_1, \dots, f_m$ using $L$ non-scalar operations, then

$$
L \ge \log_2 \deg(V),
$$

where $\deg(V)$ is the geometric degree of the affine algebraic variety $V$. In particular:

1. Computing the $n$ power functions $(x_1^d, \dots, x_n^d)$ requires at least $n \log_2 d$ non-scalar operations.
2. Computing all elementary symmetric polynomials $(e_1, \dots, e_n)$ requires $\Omega(n \log n)$ non-scalar operations.
3. Over any field $\mathbb{F}$ with $\mathrm{char}(\mathbb{F}) \nmid d$ and $d \ge 2$ (extending from the algebraically closed case because any circuit over $\mathbb{F}$ is also a circuit over its algebraic closure $\overline{\mathbb{F}}$), combining item 1 with the Baur–Strassen partial-derivatives theorem yields the explicit non-scalar lower bound $L_{\mathrm{ns}}\!\left(\sum_{i=1}^n x_i^d\right) \ge \frac{n}{3} \log_2(d - 1)$ for computing the single power-sum polynomial.

## Depends on

- [Arithmetic circuit](arithmetic-circuit.md)
- [Circuit evaluation](evaluate-3.md)

## Proof depends on

- [Baur–Strassen theorem: computing a polynomial and all its partial derivatives within a constant factor of circuit size](baur-strassen-partial-derivatives.md)

## Expansion

Add planned definition pages for non-scalar arithmetic circuit cost with divisions (extending [division-free arithmetic circuits](arithmetic-circuit.md)) and the geometric degree $\deg(V)$ of an affine algebraic variety $V \subseteq \mathbb{A}^N_{\mathbb{F}}$, plus planned proof-prerequisite pages for the affine Bézout inequality $\deg(X \cap Y) \le \deg(X) \deg(Y)$ and linear-projection degree monotonicity $\deg(\overline{\pi(X)}) \le \deg(X)$. Associate to a straight-line program with $L$ non-scalar gates $z_1, \dots, z_L$ the graph variety $W \subseteq \mathbb{A}^{n + L}$ obtained by closing the part of the $L$ quadratic gate equations where all division denominators are nonzero; apply Bézout inductively to bound $\deg(W) \le 2^L$, take the Zariski closure of the linear projection to obtain $V$ to get $\deg(V) \le 2^L$, and compute $\deg(V) = d^n$ for $(x_1^d, \dots, x_n^d)$ and $n!$ for $(e_1, \dots, e_n)$.

## Sources

- V. Strassen, "Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von Interpolationskoeffizienten", *Numerische Mathematik* 20 (1973), 238–251.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer, 1997, Chapter 8.
