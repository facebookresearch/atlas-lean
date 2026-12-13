# The Thomason simulation transfers decidability, the finite model property and tabularity

For a [normal bimodal logic](../completeness-undecidability/normal-polymodal-logic.md) $\Lambda$, Kracht and Wolter's *Thomason simulation* $\Lambda^{sim}$ is a normal monomodal logic, the logic of the simulations of the algebras of $\Lambda$; Zakharyaschev, Wolter and Chagrov take the logic of the simulations of the frames of $\Lambda$. The simulation of a bimodal frame replaces each point $x$ by a white copy $x^w$ and a black copy $x^b$, adds one terminal point $*$, and lets the single relation $\prec$ hold from $x^w$ to $*$, between $x^w$ and $x^b$ in both directions, from $x^w$ to $y^w$ when $x$ sees $y$ by the first relation, and from $x^b$ to $y^b$ when $x$ sees $y$ by the second. The node covers two facts about it.

1. There are a finitely axiomatized normal monomodal logic $\mathbf{Sim}$, a variable-free monomodal formula $\mathsf w$ true exactly at the white points, and a translation $P \mapsto P^\tau$ of bimodal into monomodal formulas, computable and defined by recursion on $P$, such that for every set $X$ of bimodal formulas

    $$
    (\mathbf K_2 \oplus X)^{sim} = \mathbf{Sim} \oplus \{\mathsf w \to P^\tau : P \in X\}.
    $$

    In particular, from a finite axiomatization of $\Lambda$ over $\mathbf K_2$ one computes a finite axiomatization of $\Lambda^{sim}$ over $\mathbf K$.
2. $\Lambda$ is decidable if and only if $\Lambda^{sim}$ is decidable; $\Lambda$ has the finite model property if and only if $\Lambda^{sim}$ has it; and $\Lambda$ is tabular if and only if $\Lambda^{sim}$ is tabular.

Here a normal logic is *decidable* when membership in it is [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), has the *finite model property* when it is the set of formulas valid in some class of finite Kripke frames, and is *tabular* when it is the set of formulas valid in some finite Kripke frame, frames and validity being, for bimodal logics, those of [Kripke frames for $\mathbf K_{\{1, 2\}}$](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md) and, for monomodal logics, those of [Kripke models](../../kripke-semantics/kripke-model.md), except that the set of points may be empty, as in the sources.

## Remarks

Kracht and Wolter state: "Given a bimodal logic $\Lambda$ we will write $\Lambda^{sim}$ for the logic $\mathsf{Th}\,(\mathsf{Alg}\,\Lambda)^{sim}$, and given a monomodal logic $\Theta$ we write $\Theta_{sim}$ for the logic $\mathsf{Th}\,(\mathsf{Alg}\,\Theta)_{sim}$. We call the map $\Lambda \mapsto \Lambda^{sim}$ the Thomason–Simulation." and "Theorem 39 The Thomason–Simulation is an isomorphism from the lattice $\mathcal E\mathbf K_2$ onto the interval $[\mathbf{Sim}, \mathsf{Th}\,\mathbf 2^\bullet]$ in the lattice $\mathcal E\mathbf K_1$." (p. 26), and "Corollary 41 Let $\Lambda = \mathbf K_2 \oplus X$. Then $\Lambda^{sim} = \mathbf{Sim} \oplus \{\mathsf w \to P^\tau | P \in X\}$. In particular, if $\Lambda$ is $n$–axiomatizable, so is $\Lambda^{sim}$." (p. 28).

They state: "Now say that a property $\mathfrak P$ transfers under simulation if $\Lambda$ has $\mathfrak P$ iff $\Lambda^{sim}$ has $\mathfrak P$." and list among the properties of "Theorem 54 (Simulation Theorem)" "finite axiomatizability" and "local (global) completeness with respect to kripke frames (finite frames)" (p. 38). The proof of Theorem 58 begins: "By the Simulation Theorem and the fact that these properties are undecidable for bimodal logics." (p. 42). Their Proposition 1 reads: "Suppose that $\vdash_2$ simulates $\vdash_1$ with respect to some interpretation $F$. Then if $\vdash_2$ is decidable, so is $\vdash_1$." (p. 3).

Zakharyaschev, Wolter and Chagrov define the simulation $L^s$ of a bimodal logic $L$ as the logic of the simulations of the frames of $L$, axiomatize it over their logic $\mathbf{Sim}$ by the translated axioms relativized to the white points (Theorem 2.16), and state, crediting Kracht 1996, that $L \mapsto L^s$ is an isomorphism from $\mathrm{NExt}\,\mathbf K_2$ onto the interval $[\mathbf{Sim}, \mathbf K_1 \oplus \Box\bot]$ whose inverse is the unsimulation, and that both maps preserve tabularity, the (global) finite model property, (global) Kripke completeness and decidability, among other properties (Theorem 2.18). Their proof derives the preservation of tabularity and the finite model property from Lemma 2.17 and an observation made in the proof, notes that $L$ is decidable whenever $L^s$ is, and refers the remaining part to Kracht 1996 and to Kracht and Wolter (§2.3, pp. 89–92 of the copy read, paraphrased).

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)
- [Kripke frames for normal polymodal logics](../kripke-completeness-undecidability/kripke-frames-for-polymodal-logics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A good expansion states the definitions on pages of their own: the simulation of a bimodal frame (Kracht and Wolter, §8, Proposition 26, pp. 17–18), the logic $\mathbf{Sim}$ with the formulas $\mathsf t$, $\mathsf w$ and $\mathsf b$ (§8, pp. 18–21; Zakharyaschev, Wolter and Chagrov give a different list of axioms, (a)–(e), p. 91), the translation $\tau$ (§10, p. 27) and the simulation of a logic (§9, p. 26). It then states the axiomatization as Lemma 40 and Corollary 41 (pp. 27–28; Lemma 2.13, Proposition 2.14 and Theorem 2.16 of the second source), and the transfer for each of the three properties on its own page: the finite model property from Theorem 54 with Theorems 43 and 52 (pp. 29–38), and tabularity and decidability from Theorem 2.18 of the second source and Lemma 2.17. The second source's Theorem 2.18 presents the transfer of all three properties in both directions as established, crediting Kracht 1996 and Kracht and Wolter; its printed proof covers tabularity and the finite model property and one direction of decidability, and for a proof of the other direction the lead in the first source is the unsimulation of §11 (Lemma 51 and Theorem 52, pp. 34–36). The two sources define the simulation differently: Kracht and Wolter's $\Lambda^{sim}$ from the algebras of $\Lambda$, the second source's $L^s$ from the frames of $L$; neither states that the two coincide, though both give the same interval and an axiomatization over their own $\mathbf{Sim}$. The transfer pages take one definition, and a page identifies the two if both are used. Kracht and Wolter also sketch the generalization to $n$ modalities, an isomorphism from the lattice of normal $n$-modal logics onto an interval of normal monomodal logics with lower end $\mathbf{Sim}(n, 1)$ (§9, pp. 26–27), which the reduction from three modalities to one on [every recursively enumerable set reduces to Kripke completeness of single-axiom normal unimodal logics](../kripke-completeness-undecidability/kripke-completeness-is-universal-for-one-modality.md) names as a lead.

## Sources

- M. Kracht and F. Wolter, "Normal Monomodal Logics Can Simulate All Others", *The Journal of Symbolic Logic* 64(1), 99–138 (1999), <https://doi.org/10.2307/2586754>. Locators are to the authors' copy dated January 22, 1997, <https://www.csc.liv.ac.uk/~frank/publ/paper10.pdf>: §2, Proposition 1, p. 3; §§8–9, pp. 17–27, Theorem 39, p. 26; §10, Lemma 40 and Corollary 41, pp. 27–28, Theorem 43, pp. 29–30; §11, Theorem 52, p. 36, and Theorem 54, p. 38; and §12, the proof of Theorem 58, p. 42.
- M. Zakharyaschev, F. Wolter and A. Chagrov, "Advanced Modal Logic", in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd edition, vol. 3, Kluwer, 2001, pp. 83–266, <https://doi.org/10.1007/978-94-017-0454-0_2>; read in the authors' preprint (TeX output dated April 23, 1997) at <http://www.csc.liv.ac.uk/~frank/publ/paper7.ps>, whose numbering is used: §2.3, Lemma 2.13 to Theorem 2.18 with its proof, pp. 89–92.
