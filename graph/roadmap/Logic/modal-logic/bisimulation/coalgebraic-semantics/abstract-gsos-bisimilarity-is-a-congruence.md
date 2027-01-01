# Abstract GSOS: universal semantics and bisimilarity as a congruence

Operational rules in abstract GSOS form automatically yield a compositional semantics, and when the behaviour functor preserves weak pullbacks this semantics identifies exactly the bisimilar programs; for concrete GSOS this is the theorem that strong bisimilarity is a congruence.

Let $\Sigma$ and $B$ be endofunctors on sets, with $\Sigma$ freely generating the term monad $T$ and $B$ cofreely generating a comonad $D$, and let $\rho \colon \Sigma(\mathrm{Id} \times B) \Rightarrow BT$ be an [abstract GSOS rule](abstract-gsos-rule.md). A *$\rho$-model* is a set $X$ with a $\Sigma$-algebra structure $h \colon \Sigma X \to X$ and a $B$-coalgebra structure $k \colon X \to BX$ such that $k \circ h = B(h^*) \circ \rho_X \circ \Sigma\langle \mathrm{id}, k \rangle$, where $h^* \colon TX \to X$ extends $h$; these are the bialgebras of the distributive law of $T$ over $D$ induced by $\rho$.

**Theorem (Turi and Plotkin).**

1. There is an initial $\rho$-model, carried by the closed terms $T\emptyset$ with the operational semantics given by the rules, and a final $\rho$-model, carried by the final $D$-coalgebra, whose carrier is that of the final $B$-coalgebra; the unique morphism from the first to the second is at once the initial-algebra semantics and the final-coalgebra semantics of the programs.
2. Two $B$-bisimilar programs have the same universal semantics. If $B$ preserves weak pullbacks, the converse also holds, so the universal semantics is fully abstract for $B$-bisimulation, and every $\rho$-model has a final bicongruence.

Here a *$B$-bisimulation* between two $B$-coalgebras is a span of $B$-coalgebra morphisms into them, and two programs are $B$-bisimilar when some $B$-bisimulation between the coalgebra of closed terms and itself has an element mapped to the first program by one leg and to the second by the other. A *bicongruence* of a $\rho$-model is a span of $\rho$-model morphisms. The first sentence of item 2 holds for every $B$ by finality: the two legs of a $B$-bisimulation, composed with the unique morphism into the final $B$-coalgebra, are both coalgebra morphisms into it, hence equal. For the converse, weak pullback preservation makes the pullback of the unique morphism into the final coalgebra along itself, the pairs of programs with the same universal semantics, a $B$-bisimulation.

For the behaviour functor $BX = (\mathcal{P}_{\mathrm{fin}}X)^A$ of image-finite labelled transition systems with finite $A$, which preserves weak pullbacks, this specializes to the theorem of Bloom, Istrail and Meyer: for an image-finite set of GSOS rules, strong bisimilarity on closed terms is a congruence for all operators of the signature. Tree rules allow lookahead on transitions of arguments. For an allowed set of tree rules, Theorem 6.1 gives a natural transformation $\Sigma D \Rightarrow BT$. If the rules are also *safe*, meaning that the target of every conclusion is a variable or a single operator applied to variables, the transformation has the more restrictive dual type $\Sigma D \Rightarrow B(\mathrm{Id} + \Sigma)$. It is for these allowed sets of safe tree rules that the same congruence result applies.

## Depends on

- [Abstract GSOS rule](abstract-gsos-rule.md)
- [The natural transformation of an image-finite set of GSOS rules](natural-transformation-of-a-gsos-rule-set.md)
- [Lambek's lemma for final coalgebras](lambek-lemma-for-final-coalgebras.md)

## Proof depends on

- [The natural transformation of an image-finite set of GSOS rules](natural-transformation-of-a-gsos-rule-set.md)
- [Lambek's lemma for final coalgebras](lambek-lemma-for-final-coalgebras.md)

## Expansion

Needs pages for $B$-bisimulations as spans of coalgebra morphisms (Definition 4.1), for bicongruences as spans of $\rho$-model morphisms, for distributive laws of a monad over a comonad, for bialgebras and $\rho$-models, and for weak pullback preservation. The proof splits into the lifting correspondence (Theorem 7.1), the adjunctions of Theorems 7.2–7.3 giving initial and final bialgebras, the finality argument for the unconditional direction of item 2, and the full abstraction and final bicongruence corollaries. The concrete congruence theorem of Bloom, Istrail and Meyer for GSOS is a separate page.

## Sources

- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291, [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), open copy [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/215), [PDF](https://era.ed.ac.uk/bitstreams/43947d9f-ee38-46c0-b2e8-aec1c8229168/download): Section 4, Proposition 4.1 and the discussion after it (the final $B$-coalgebra $G_B 1$; for $(\mathcal{P}_{\mathrm{fin}}X)^A$ it exists); Section 5 (operational monads and structural recursion); Section 6, Definition 6.1 (tree rules and safety), Theorem 6.1 (naturality of (14), of type $\Sigma D \Rightarrow BT$, for allowed sets), and the remark after its proof (dual type (12) for allowed sets of safe rules); Section 7.1 (distributive laws, Theorem 7.1), Section 7.2 (bialgebras and $\rho$-models, equation (15)), Section 4, Definition 4.1 (coalgebraic bisimulation as a span of coalgebra homomorphisms); Section 7.3, Corollaries 7.1–7.3 (initial and final $\rho$-models and the universal semantics), Corollary 7.4 (full abstraction for $B$-bisimulation when $B$ preserves weak pullbacks) and Corollary 7.5 with the discussion before it (bicongruences as spans of bialgebra homomorphisms; final bicongruence under weak pullback preservation, specialized to the congruence property of bisimulation for GSOS and for allowed sets of safe tree rules).
- B. Klin and B. Nachyła, "Distributive laws and decidable properties of SOS specifications", EXPRESS/SOS 2014, *EPTCS* 160, 79–93, [doi:10.4204/EPTCS.160.8](https://doi.org/10.4204/EPTCS.160.8): Section 1 (specifications giving rise to distributive laws induce a coalgebra on closed terms for which bisimilarity is a congruence, and an interpretation of the signature on the final coalgebra).
- J. J. M. M. Rutten, "Universal coalgebra: a theory of systems", *Theoretical Computer Science* 249(1), 2000, 3–80, [doi:10.1016/S0304-3975(00)00056-6](https://doi.org/10.1016/S0304-3975%2800%2900056-6); read in the report version CWI CS-R9652 ([open copy](https://ir.cwi.nl/pub/4802)), whose numbering is cited here: Section 4, Theorem 4.3 (if the functor preserves weak pullbacks, the pullback of two homomorphisms is a bisimulation) and Section 5, Proposition 5.7 (the kernel of a homomorphism is a bisimulation equivalence, under weak pullback preservation).
