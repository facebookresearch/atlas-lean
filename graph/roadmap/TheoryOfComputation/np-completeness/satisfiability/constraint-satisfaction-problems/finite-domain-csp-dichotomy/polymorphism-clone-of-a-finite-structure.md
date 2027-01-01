# Polymorphism family Pol(A) of a finite relational structure

Let $\mathbb{A} = (\sigma, d, L)$ be a finite relational structure encoded as a triple consisting of a finite list of natural-number arities $\sigma = (r_0, \dots, r_{k-1})$, a domain size $d \in \mathbb{N}$ specifying the domain $D = \{0, \dots, d - 1\}$, and a finite list $L = (L_0, \dots, L_{\ell - 1})$ of lists of natural-number tuples. For each symbol index $s \in \{0, \dots, k - 1\}$, its [basic relation](basic-relation.md) $R_s \subseteq D^{r_s}$ consists of all tuples $t : \{0, \dots, r_s - 1\} \to D$ whose list of values $(t(0), \dots, t(r_s - 1))$ (the empty list when $r_s = 0$) occurs in the $s$-th entry of $L$, taking the empty list when $s \ge \ell$ (so $R_s = \emptyset$ in that case; tuples in $L_s$ of length different from $r_s$ or containing values at least $d$ match no tuple in $D^{r_s}$, and duplicate entries do not affect membership).

For each $n \in \mathbb{N}$, an [$n$-ary operation](operation.md) on $D$ is a function $f : D^n \to D$. Such an operation [preserves](preserves.md) an $m$-ary relation $S \subseteq D^m$ if for every $n$-tuple of elements $\bar a = (\bar a^i)_{i \in \{0, \dots, n - 1\}}$ of $S$ (the empty family when $n = 0$), the $m$-tuple obtained by applying $f$ coordinatewise,

$$
j \mapsto f\bigl((a^i_j)_{i \in \{0, \dots, n - 1\}}\bigr) \qquad (j \in \{0, \dots, m - 1\})
$$

(for $n, m \ge 1$, the tuple $\bigl(f(a^0_0, \dots, a^{n-1}_0), \dots, f(a^0_{m-1}, \dots, a^{n-1}_{m-1})\bigr)$, and for $m = 0$, the unique empty tuple), again lies in $S$. An $n$-ary operation $f : D^n \to D$ is a [polymorphism](is-polymorphism.md) of $\mathbb{A}$ if $n \ge 1$ and $f$ preserves $R_s$ for every $s \in \{0, \dots, k - 1\}$.

The **polymorphism family** $\mathrm{Pol}(\mathbb{A})$ assigns to each natural number $n \in \mathbb{N}$ the set $\mathrm{Pol}(\mathbb{A})(n)$ of all $n$-ary polymorphisms of $\mathbb{A}$. By the positive-arity requirement $n \ge 1$, $\mathrm{Pol}(\mathbb{A})(0) = \emptyset$. The definition imposes no well-formedness assumption on $\mathbb{A}$: empty signatures ($k = 0$), zero arities ($r_s = 0$), the empty domain ($d = 0$), missing relation lists ($s \ge \ell$), and malformed or duplicate tuples in $L$ are all included. When $k = 0$, every operation of arity $n \ge 1$ lies in $\mathrm{Pol}(\mathbb{A})(n)$ vacuously; when $R_s = \emptyset$ and $n \ge 1$, preservation of $R_s$ holds vacuously.

## Remarks

Related definitions and results for $\mathrm{Pol}(\mathbb{A})$ over well-formed finite relational templates have pages of their own:

- [Polymorphisms clone wanted](polymorphisms-clone-wanted.md) states that for a [well-formed template](template-well-formed.md) $\mathbb{A}$ (arbitrary nonempty finite domain, finite signature with positive arities), positive-arity polymorphisms coincide via [power maps](power-map.md) with homomorphisms from the [$n$-th categorical power](categorical-power.md) $\mathbb{A}^n \to \mathbb{A}$, contain all projections, are closed under superposition (hence form a clone), coincide at arity $1$ via [unary maps](unary-map.md) with endomorphisms of $\mathbb{A}$, and preserve every [primitive-positive definable relation](ppdefinable.md).
- [Is Idempotent](is-idempotent.md) defines idempotence ($f(x, \dots, x) = x$ for all $x \in D$) as a separate property of an operation.
- [PPDefinable](ppdefinable.md), built from [relation and equality atoms](ppatom.md) and their [satisfaction](realize.md), defines parameter-free primitive-positive definability of relations on $D$.

The source's claims beyond the statement above. Bulatov, Jeavons and Krokhin define $\mathrm{Pol}(\Gamma)$ as an unindexed subset of the set $O_A$ of all finitary operations on a set $A$ preserving every relation in $\Gamma$, without imposing a positive-arity guard $n \ge 1$ or fixing a finite relational signature (Section 2.4, Definitions 2.19 and 2.20, p. 728).

## Sources

- Andrei Bulatov, Peter Jeavons and Andrei Krokhin, "Classifying the Complexity of Constraints Using Finite Algebras", *SIAM Journal on Computing* 34(3) (2005), pp. 720-742, doi:10.1137/S0097539700376676, Section 2.4, Definitions 2.19 and 2.20, p. 728 (polymorphisms and $\mathrm{Pol}(\Gamma)$); Section 2.3, Definition 2.14, pp. 726-727, and Section 2.4, Proposition 2.21, p. 728 (pp-definable relations and preservation); Section 2.4, Definition 2.26, p. 729, and Section 3, pp. 730-731 (projections and composition); Section 4, Definition 4.5, p. 732 (idempotent operations).
- Dmitriy Zhuk, "A Proof of the CSP Dichotomy Conjecture", arXiv:1704.01914v11 (2020), Section 1, p. 2 (preservation of relations, endomorphisms and idempotent operations) and Section 3, p. 6 (clones); conference version FOCS 2017, doi:10.1109/FOCS.2017.38 (not read; unverified); journal version *Journal of the ACM* 67(5) (2020), doi:10.1145/3402029 (not read; unverified).
