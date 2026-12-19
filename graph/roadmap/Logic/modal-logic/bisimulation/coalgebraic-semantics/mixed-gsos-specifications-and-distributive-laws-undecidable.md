# Klin–Nachyła: whether a mixed GSOS specification induces a distributive law is undecidable

GSOS laws and their duals, coGSOS laws, both induce distributive laws of a monad over a comonad, and both are special cases of a common type of natural transformation; but for that common type, inducing a distributive law is undecidable even for concrete rule sets.

Let $\Sigma$ be a signature functor with free monad $\Sigma^*$ and $B$ a behaviour functor with cofree comonad $B^\infty$ on sets. A *biGSOS law* is a natural transformation $\rho \colon \Sigma B^\infty \Rightarrow B\Sigma^*$. [GSOS laws](gsos-rules-as-natural-transformations.md) and coGSOS laws give biGSOS laws by composing with the evident injections and projections. A distributive law $\lambda \colon \Sigma^* B^\infty \Rightarrow B^\infty \Sigma^*$ *extends* $\rho$ if it agrees with $\rho$ on terms of depth one and behaviours of depth one; $\rho$ *induces* a distributive law if exactly one distributive law extends it. For stream systems ($BX = A \times X$) and for labelled transition systems ($BX = \mathcal{P}_\omega(A \times X)$), a rule specification is *mixed-GSOS* if every rule is a GSOS rule or a coGSOS rule and, for each operator, the rules defining it are all of one kind.

**Theorem (Klin and Nachyła).**

1. Every GSOS law and every coGSOS law induces a distributive law: exactly one distributive law extends its associated biGSOS law.
2. For stream systems, it is undecidable whether a given mixed-GSOS specification extends to a unique distributive law.
3. For labelled transition systems, $BX = \mathcal{P}_\omega(A \times X)$, the same problem is undecidable.

The undecidability results reduce the termination problem for queue machines. Small examples show both ways uniqueness can fail: with one constant and one unary operator on streams, a rule using lookahead can make every candidate law require a term $\tau$ with $\tau = q(\tau)$, so no distributive law extends the specification, while a slight change of the rule gives two different extending laws. Consequently the common generalization of GSOS and coGSOS does not yield a rule format that is complete for specifications mixing the two kinds of rules.

## Depends on

- [GSOS rules are natural transformations](gsos-rules-as-natural-transformations.md)
- [Abstract GSOS: universal semantics and bisimilarity as a congruence](abstract-gsos-bisimilarity-is-a-congruence.md)

## Proof depends on

- [GSOS rules are natural transformations](gsos-rules-as-natural-transformations.md)
- [Abstract GSOS: universal semantics and bisimilarity as a congruence](abstract-gsos-bisimilarity-is-a-congruence.md)
- [GSOS laws and coGSOS laws induce unique distributive laws](gsos-and-cogsos-laws-induce-distributive-laws.md)
- [Termination of queue machines is undecidable](queue-machine-termination-undecidable.md)

## Expansion

- Define a queue machine $M = (Q, A, \$, q_1, \delta_0, \delta_1, \delta_2)$: a finite set $Q$ of states, a finite alphabet $A$ with a chosen letter $\$$, a starting state $q_1$ and partial functions $\delta_0 \colon Q \rightharpoonup Q \times A$, $\delta_1 \colon Q \times A \rightharpoonup Q \times A$, $\delta_2 \colon Q \times A \times A \rightharpoonup Q \times A$ such that for all $q, a, b$ exactly one of $\delta_0(q)$, $\delta_1(q, a)$, $\delta_2(q, a, b)$ is defined, acting on configurations $(q, w) \in Q \times A^*$ by $(q, w) \to (q', wc)$ if $\delta_0(q) = (q', c)$, $(q, aw) \to (q', wc)$ if $\delta_0(q)$ is undefined and $\delta_1(q, a) = (q', c)$, and $(q, abw) \to (q', wc)$ if $\delta_0(q)$ and $\delta_1(q, a)$ are undefined and $\delta_2(q, a, b) = (q', c)$, and terminating when it reaches a configuration with no successor (Klin and Nachyła, 2014, arXiv:1408.1458v1, Definition 18).
- Define, for a queue machine $M = (Q, A, \$, q_1, \delta_0, \delta_1, \delta_2)$, the mixed-GSOS stream specification $\rho_M$ over the signature $\Sigma X = 1 + Q \times X$, with the rule $C \xrightarrow{\$} q_1(C)$ and, for $q, q' \in Q$ and $a, b, c \in A$, the rule $q(x) \xrightarrow{c} q'(x)$ when $\delta_0(q) = (q', c)$, the rule $\dfrac{x \xrightarrow{a} y}{q(x) \xrightarrow{c} q'(y)}$ when $\delta_0(q)$ is undefined and $\delta_1(q, a) = (q', c)$, and the rule $\dfrac{x \xrightarrow{a} y \xrightarrow{b} z}{q(x) \xrightarrow{c} q'(z)}$ when $\delta_0(q)$ and $\delta_1(q, a)$ are undefined and $\delta_2(q, a, b) = (q', c)$ (Klin and Nachyła, 2014, arXiv:1408.1458v1, Section 5, rules (6)).
- Prove that if $M$ makes $n - 1$ steps $(q_1, w_1) \to \cdots \to (q_n, w_n)$ from $(q_1, \$)$, then every distributive law extending $\rho_M$ sends $C$ to a stream beginning $\tau_0 \xrightarrow{\$} \tau_1 \xrightarrow{a_1} \cdots \xrightarrow{a_{n-1}} \tau_n$ with $\tau_0 = C$, $a_i$ the letter appended in the $i$-th step and $\tau_i = q_i(\tau_j)$ for $j = i - |w_i|$ (Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 20).
- Prove that if $M$ does not terminate from $(q_1, \$)$ then at most one distributive law extends $\rho_M$ (Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 21).
- Prove that if $M$ does not terminate from $(q_1, \$)$ then some distributive law extends $\rho_M$ (Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 22).
- Prove that if $M$ terminates from $(q_1, \$)$ then no distributive law extends $\rho_M$ (Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 23).
- Prove that for the specification $\rho_{\mathrm{EXT}}$ obtained from $\rho_M$ by adding the rules $\dfrac{x \xrightarrow{a} y \quad y \not\to}{q(x) \xrightarrow{a} q(x)}$, for $q \in Q$ and $a \in A$ with $\delta_0(q)$ and $\delta_1(q, a)$ undefined, read as a mixed-GSOS specification for $BX = \mathcal P_\omega(A \times X)$, every distributive law extending it sends $C$ to a tree that begins with a single path $\tau_0 \xrightarrow{\$} \tau_1 \xrightarrow{a_1} \cdots \xrightarrow{a_{n-1}} \tau_n$ whenever $M$ makes $n - 1$ steps, with $\tau_0 = C$, $a_i$ the letter appended in the $i$-th step and $\tau_i = q_i(\tau_j)$ for $j = i - |w_i|$ (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 25).
- Prove that if $M$ does not terminate from $(q_1, \$)$ then at most one distributive law extends $\rho_{\mathrm{EXT}}$ (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 26).
- Prove that if $M$ does not terminate from $(q_1, \$)$ then some distributive law extends $\rho_{\mathrm{EXT}}$ (stated without proof in Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 27).
- Prove that if $M$ terminates from $(q_1, \$)$ then no distributive law extends $\rho_{\mathrm{EXT}}$ (Klin and Nachyła, 2014, arXiv:1408.1458v1, Lemma 28).

## Sources

- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8): Section 1 (GSOS and coGSOS laws), Section 3, Definitions 11–13 (biGSOS laws, mixed-GSOS specifications, extension), Examples 14 and 15 (no extension and non-unique extension), Lemma 16 and Theorem 17 (GSOS and coGSOS laws induce distributive laws), Section 4, Theorem 19 (queue machine termination), Section 5, Theorem 24 (streams) and Section 6, Theorem 29 (labelled transition systems).
- arXiv:1408.1458v1 (2014), read; published as B. Klin and B. Nachyła, *Distributive laws and decidable properties of SOS specifications*, EXPRESS/SOS 2014, EPTCS 160 (2014), 79–93. The step locators follow the arXiv version.
