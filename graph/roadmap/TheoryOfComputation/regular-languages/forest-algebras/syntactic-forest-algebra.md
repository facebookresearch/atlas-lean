# Syntactic forest algebra of a forest language

Every forest language has a smallest forest algebra recognizing it, built exactly as the syntactic monoid of a word language is built from two-sided contexts.

Let $L \subseteq H_A$ be a forest language over a finite alphabet $A$. A forest algebra $(H, V)$ *recognizes* $L$ when there are a morphism $\alpha \colon A^\Delta \to (H, V)$ and a subset $X \subseteq H$ with $L = \alpha^{-1}(X)$. Define an equivalence $\sim_L$ on forests by $s \sim_L s'$ when, for every context $p \in V_A$, the forests $ps$ and $ps'$ are both in $L$ or both outside $L$; define $\sim_L$ on contexts by $p \sim_L p'$ when $ps \sim_L p's$ for every forest $s$. These two relations form a congruence of the free forest algebra $A^\Delta$, and the quotient $(H_L, V_L)$ is the *syntactic forest algebra* of $L$; the projection $\alpha_L \colon A^\Delta \to (H_L, V_L)$ is the *syntactic morphism*.

The syntactic morphism recognizes $L$ and is surjective, and $(H_L, V_L)$ divides every forest algebra that recognizes $L$, division meaning being a quotient of a subalgebra.

**Remarks.** Contexts here include those whose hole has no parent, such as $\square + t$, so two forests are equivalent only if they behave the same when siblings are added beside them, not only when they are placed below a node. For a finite alphabet $A$ with at least two letters and $a\in A$, the language of forests containing a node labelled $a$ has syntactic forest algebra $\mathcal U_1$: its horizontal monoid is $\{0,\infty\}$, with identity $0$ and absorbing element $\infty$, and its vertical monoid consists of the identity and the constant map with value $\infty$ (Bojańczyk, Straubing and Walukiewicz, §5, p. 15).

## Depends on

- [The forest algebra of forests and contexts](forest-algebra-of-forests-and-contexts.md)
- [Homomorphisms of forest algebras](forest-algebra-homomorphisms.md)
- [Insertion-preserving forest algebra morphisms](insertion-preserving-forest-algebra-morphisms.md)

## Proof depends on

- [The forest algebra of forests and contexts](forest-algebra-of-forests-and-contexts.md)
- [Insertion-preserving forest algebra morphisms](insertion-preserving-forest-algebra-morphisms.md)

## Expansion

Separate pages could state that $\sim_L$ is a congruence of $A^\Delta$ and the minimality property (factorization through every surjective morphism recognizing $L$) as lemmas, with the definition of division of forest algebras; Bojańczyk, Straubing and Walukiewicz prove that division and transformation-monoid division coincide (Section 4.2, Lemma 4.1).

For the factorization claim, Bojańczyk and Walukiewicz use surjective, insertion-preserving recognizing morphisms (Definition 3.7 and Proposition 3.14).

## Sources

- M. Bojańczyk, H. Straubing and I. Walukiewicz, "Wreath products of forest algebras, with applications to tree logics", *Logical Methods in Computer Science* 8(3:19), 2012, [doi:10.2168/LMCS-8(3:19)2012](https://doi.org/10.2168/LMCS-8%283%3A19%292012), published journal edition: Section 4.2 (recognition, syntactic morphism and syntactic forest algebra, minimality, the syntactic congruence on forests, and division), and Section 5, p. 15 (the syntactic algebra $\mathcal U_1$).
- M. Bojańczyk and I. Walukiewicz, “Forest algebras”, in [*Logic and Automata: History and Perspectives*](https://archive.illc.uva.nl/TLG/index.php%3Fpage=10_1_3_2.html), Amsterdam University Press, 2008, §3, Definitions 3.7, 3.11 and 3.13, Lemma 3.12 and Proposition 3.14, pp. 113–115 (surjective recognition, congruence, quotient and factorization).
- M. Bojańczyk, L. Segoufin and H. Straubing, "Piecewise testable tree languages", *Logical Methods in Computer Science* 8(3:26), 2012, [doi:10.2168/LMCS-8(3:26)2012](https://doi.org/10.2168/LMCS-8%283%3A26%292012), published journal edition: Section 3, paragraph after the universal property (the relations $\sim_L$ on forests and on contexts, the congruence, the quotient $(H_L, V_L)$ and the syntactic morphism $\alpha_L$, which recognizes $L$).
