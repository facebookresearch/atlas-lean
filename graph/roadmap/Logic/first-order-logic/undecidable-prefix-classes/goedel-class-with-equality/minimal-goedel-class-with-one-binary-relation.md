# The class ∀²∃ with equality, unary relations and one binary relation is a conservative reduction class

The [prefix-vocabulary class](../prefix-vocabulary-classes.md) $[\forall^2\exists, (\omega, 1), (0)]_=$ is a [conservative reduction class](../kahr-class/conservative-reduction-classes.md): its members are the prenex sentences $\forall x\, \forall y\, \exists z\, \varphi$ with $\varphi$ [quantifier-free](../../automated-deduction/is-quantifier-free.md), built with equality from any number of unary relation symbols and at most one binary relation symbol, without relation symbols of higher arity and without constant and function symbols.

## Remarks

Goldfarb's minimal Gödel class with identity consists of the formulas of his Gödel class with identity that have a single existential quantifier, that is, the $\forall\forall\exists$ formulas with identity (p. 1237). His Theorem 4 (§5, p. 1249) is stated for the formulas in that class whose vocabulary has, besides monadic letters, a single dyadic predicate letter; the page reads this as at most one dyadic letter, as the class $[\forall^2\exists, (\omega, 1), (0)]_=$ of Börger, Grädel and Gurevich does. Börger, Grädel and Gurevich prove that $[\forall^2\exists, (\omega, 1), (0)]_=$ is a conservative reduction class (Theorem 4.3.1, p. 161; Theorem 4.0.1, p. 150), and list it among the minimal undecidable standard classes (Table 1.1, class (14), p. 10). Goldfarb calls a class $C$ *conservative* when some effective map $\varphi$ sends every quantificational formula $F$ into $C$ so that $F$ is satisfiable exactly when $\varphi(F)$ is, and finitely satisfiable exactly when $\varphi(F)$ is (p. 1237). The page reads *conservative* as a conservative reduction class in the linked sense, which follows Börger, Grädel and Gurevich and, unlike Goldfarb's definition, also requires membership in the class to be decidable.

The source's claims beyond the statement above. Without the bound on dyadic letters, Goldfarb proves the minimal Gödel class with identity unsolvable (Theorem 2, p. 1244) and conservative (Theorem 3, p. 1245).

## Depends on

- [Prefix-vocabulary classes](../prefix-vocabulary-classes.md)
- [Conservative reduction classes](../kahr-class/conservative-reduction-classes.md)
- [Quantifier-free formulas](../../automated-deduction/is-quantifier-free.md)

## Proof depends on

- [The Kahr–Moore–Wang class is a conservative reduction class](../kahr-class/kahr-moore-wang-class-is-a-conservative-reduction-class.md)

## Expansion

Goldfarb proves the theorem in three steps. In §3 (pp. 1241–1244) a sentence $G = \forall x\, \forall y\, \exists z\, H$, whose matrix is the conjunction of seventeen clauses over the unary letters $Z$, $I$, $D$, $B_1$, $B_2$ and the binary letters $S$, $P_1$, $P_2$, $L_1$, $L_2$, $N$, $Q$, $R_1$, $R_2$, is shown to have a model with universe $\mathbb N \cup \mathbb N^2$, through an explicit Skolem function for $z$ (Lemma 1), and every model of $G$ is shown to contain distinct elements $\mathbf 0, \mathbf 1, \mathbf 2, \ldots$ with properties (A)–(E) (Lemma 2); two further clauses encode a $\forall\exists\forall$ formula and give Theorem 2. In §4 (pp. 1244–1248) the clauses are changed and a binary letter $M$, unary letters $E$ and $W$, and unary letters $A_\Phi$ and $A^*_\Phi$ for each binary letter $\Phi$ of the encoded formula are added, so that for each $\forall\exists\forall$ formula $J$ whose atomic subformulas have the forms $\Phi xy$, $\Phi yx$, $\Phi uy$ and $\Phi yu$ a sentence $G_J$ in Goldfarb's minimal Gödel class with identity has a model, or a finite model, exactly when $J$ has one (Lemmas 1–4 and Theorem 3); the source cites Wang (its reference [22]) for the conservativeness of this subclass of the $\forall\exists\forall$ class (the formulas that Kahr, Moore and Wang call *restricted*, as described on [The Kahr–Moore–Wang class is undecidable](../kahr-class/kahr-moore-wang-class-is-undecidable.md)), and Dreben and Goldfarb, *The decision problem*, p. 130, for the form of the finite models of $\forall\exists\forall$ formulas used in Lemma 2. In §5 (pp. 1248–1249) the ten binary letters of $G_J$ are replaced by formulas in one binary letter $R$ and the unary letters $C_i$ and $C_i^j$, which gives Theorem 4. A good expansion links pages for $G$ and its two lemmas, for $G_J$ and Lemmas 1–4 of §4, for Wang's conservative subclass of the $\forall\exists\forall$ class, for the form of finite models, and for the translation of §5. Börger, Grädel and Gurevich prove the theorem in four steps from the Kahr–Moore–Wang class $[\forall\exists\forall, (0, \omega), (0)]$ (Sections 4.3.1–4.3.4, pp. 163–187).

## Sources

- W. D. Goldfarb, "The unsolvability of the Gödel class with identity", *The Journal of Symbolic Logic* 49(4):1237–1252, 1984, doi:[10.2307/2274274](https://doi.org/10.2307/2274274), read in the copy in Harvard University's DASH repository (a scan of the published article, with its page numbers): the introduction, p. 1237, and §§3–5, Theorems 2–4 and their proofs, pp. 1241–1249.
- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:[10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), read in the authors' copy at <https://web.eecs.umich.edu/~gurevich/Books/00.pdf>, whose printed page numbers are used: Table 1.1, p. 10; Theorem 4.0.1, p. 150; and Section 4.3, Theorem 4.3.1 and Sections 4.3.1–4.3.4, pp. 161–187.
