# Fenner–Green–Homer–Pruim: NQP equals coC=P

Fenner, Green, Homer and Pruim showed that the languages accepted with nonzero probability by polynomial-time quantum Turing machines with algebraic amplitudes form exactly the class coC=P, so deciding whether a quantum computation can accept is hard for the polynomial hierarchy under randomized reductions.

**Theorem (Fenner–Green–Homer–Pruim, 1999).** Let $\mathrm{NQP}$ be the class of languages $L$ for which there is a quantum Turing machine $M$, running in time bounded by a polynomial, whose finitely many transition amplitudes are fixed algebraic numbers (so they generate a fixed number field depending only on $M$, not on the input), such that for every input $x$, $x \in L$ if and only if $M$ accepts $x$ with nonzero probability. Let $\mathrm{coC_{=}P}$ be the class of languages $\{x : f(x) \ne 0\}$ with $f \in \mathrm{GapP}$.

(a) $\mathrm{NQP} = \mathrm{coC_{=}P}$. Moreover, $\mathrm{coC_{=}P}$ is already contained in the class defined in the same way with all amplitudes in $\{0, \pm 1/\sqrt{2}, \pm 1\}$, and also with all amplitudes in $\{0, \pm 3/5, \pm 4/5, \pm 1\}$.

(b) Consequently, the quantum acceptance possibility problem (given such a machine and an input, decide whether the acceptance probability is nonzero) is hard for the polynomial hierarchy under polynomial-time randomized reductions, by the Toda–Ogiwara theorem that $\mathrm{C_{=}P}$ is hard for $\mathrm{PH}$ under randomized reductions.

No deterministic Turing-reduction consequence such as $\mathrm{PH} \subseteq \mathrm{P}^{\mathrm{NQP}}$ is claimed here.

## Expansion

For $\mathrm{coC_{=}P} \subseteq \mathrm{NQP}$, given $f \in \mathrm{GapP}$, Hadamard and reversible classical gates build a machine with a unique accepting configuration reached with amplitude exactly $-f(x)/2^{p(n)/2}$, so the acceptance probability is $f(x)^2/2^{p(n)}$, which is nonzero exactly when $f(x) \ne 0$. For $\mathrm{NQP} \subseteq \mathrm{coC_{=}P}$, choose real algebraic numbers $\alpha_1, \dots, \alpha_s$ linearly independent over $\mathbb{Q}$ spanning the relevant field; expanding the acceptance probability as a sum over computation paths gives $\Pr[M \text{ accepts } x] = D^{-t(n)} \sum_{j=1}^{s} f_j(x) \alpha_j$ with $f_j \in \mathrm{GapP}$ and a positive integer $D$, and by linear independence this vanishes exactly when every $f_j(x)$ is $0$, a condition expressible by a single $\mathrm{GapP}$ function (for example $\sum_j f_j(x)^2$). Part (b) composes (a) with the randomized reduction of $\mathrm{PH}$ to $\mathrm{C_{=}P}$; an exact zero test is not a counting oracle, so Toda's deterministic theorem $\mathrm{PH} \subseteq \mathrm{P}^{\#\mathrm{P}}$ does not by itself yield a deterministic reduction.

Key unstated prerequisites needed before this node is ready for formalization:

- $\mathrm{GapP}$ functions, the classes $\mathrm{C_{=}P}$ and $\mathrm{coC_{=}P}$, and closure of $\mathrm{GapP}$ under sums and products.
- Path-sum expansion of quantum Turing machine acceptance probabilities with algebraic amplitudes, and a basis of the amplitude field over $\mathbb{Q}$.
- The Toda–Ogiwara theorem: $\mathrm{PH}$ reduces to $\mathrm{C_{=}P}$ under polynomial-time randomized reductions.

## Depends on

- [Acceptance probabilities of Gaussian-rational circuits as GapP ratios](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/remaining-clauses-of-path-sum-expansion-of-circuit-amplitude.md)
- [BQP is contained in PP](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/bqp-subset-pp.md)

## Proof depends on

- [Acceptance probabilities of Gaussian-rational circuits as GapP ratios](../../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/remaining-clauses-of-path-sum-expansion-of-circuit-amplitude.md)

## Sources

- S. Fenner, F. Green, S. Homer and R. Pruim, “Determining acceptance possibility for a quantum computation is hard for the polynomial hierarchy”, *Proceedings of the Royal Society of London. Series A: Mathematical, Physical and Engineering Sciences* 455(1991) (1999), 3953–3966, [doi:10.1098/rspa.1999.0485](https://doi.org/10.1098/rspa.1999.0485) (Theorem 1.1 and Corollary 1.2; Theorems 3.2 and 3.3 for the two inclusions; Section 4, Theorem 4.1, for arbitrary algebraic amplitudes; Appendix, Theorem A.1, for amplitudes in $\{0, \pm 3/5, \pm 4/5, \pm 1\}$).
- S. Toda and M. Ogiwara, “Counting classes are at least as hard as the polynomial-time hierarchy”, *SIAM Journal on Computing* 21(2) (1992), 316–328, [doi:10.1137/0221023](https://doi.org/10.1137/0221023) (randomized hardness of $\mathrm{C_{=}P}$ for $\mathrm{PH}$).
