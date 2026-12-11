# Truth preservation for the ALC translation

**A bijection of raw terms.** Fix concept names $N_C$ and role names $N_R$. Take one distinct
propositional letter $p_A$ for each $A\in N_C$ and no other letters. Consider the **finite trees**
of the following two grammars, where $A\in N_C$ and $r\in N_R$:

$$
C ::= A \mid \top \mid \bot \mid \neg C \mid (C\sqcap C) \mid (C\sqcup C)
      \mid \exists r.C \mid \forall r.C ,
$$

$$
\varphi ::= p_A \mid \top \mid \bot \mid \neg\varphi \mid (\varphi\wedge\varphi)
       \mid (\varphi\vee\varphi) \mid \langle r\rangle\varphi \mid [r]\varphi .
$$

Each alternative is a separate constructor. The translation $t$ renames each constructor of the
first grammar to the constructor in the same position in the second, recursively translating its
children and retaining the role index. Thus $t(\exists r.C)=\langle r\rangle t(C)$ and
$t(\forall r.C)=[r]t(C)$. Renaming in the opposite direction gives $u$. Induction on the two
grammars gives $u(t(C))=C$ and $t(u(\varphi))=\varphi$ as literal tree equalities. This bijection
is between **raw ALC and raw modal trees**, not between either grammar and the core concept type.

**Desugaring for semantics.** A core ALC concept uses indexed unary modal propositions. Write
$a_A$ for its atom constructor, $0$ for falsity, $n(x)$ for negation, $o(x,y)$ for disjunction,
and $d_r(x)$ for `triangle` with index $r$ and its single argument equal to $x$. These are the
five core constructors. Define a separate map $e$ from raw ALC terms into this type; the clauses
below specify the chosen expansions of the derived connectives. For $x=e(C)$ and $y=e(D)$,

$$
\begin{aligned}
e(A)&=a_A, & e(\top)&=n(0), & e(\bot)&=0,\\
e(\neg C)&=n(x), & e(C\sqcap D)&=n(o(n(x),n(y))), & e(C\sqcup D)&=o(x,y),\\
e(\exists r.C)&=d_r(x), & e(\forall r.C)&=n(d_r(n(x))).
\end{aligned}
$$

For example, $\forall r.A$ and $\neg\exists r.\neg A$ have different roots as raw ALC terms;
$t$ sends them to the distinct raw trees $[r]p_A$ and $\neg\langle r\rangle\neg p_A$.
But $e$ sends **both** to $n(d_r(n(a_A)))$. In particular, $u$ is not an inverse to desugaring.

**Truth preservation.** An interpretation $I$ on a nonempty domain $W$ gives a Kripke model
$M_I$ with $R_r=r^I$ and $V(p_A)=A^I$. Conversely these data recover the interpretation of the
concept and role names; they do not recover any denotations assigned to individual names. For
every raw concept $C$ and $w\in W$,

$$
w\in C^I \quad\Longleftrightarrow\quad e(C)\text{ holds at }w\text{ in the core model of }I
\quad\Longleftrightarrow\quad M_I,w\models t(C).
$$

Induct on $C$. Atoms use the same valuation, and the Boolean clauses follow from complement,
intersection and union. For $\exists r.C$, the core triangle and the raw diamond both ask for an
$r$-successor satisfying the child. For $\forall r.C$, the desugaring excludes a successor at
which the child fails. This is exactly the truth condition of the raw box, including when there
are no successors.

With the **empty TBox**, `ConceptSatisfiable` applied to $e(C)$ holds iff $t(C)$ is satisfiable
in multimodal $K$: both quantify over some model and point. Likewise `IsSubsumedBy` applied to
$e(C),e(D)$ with the empty TBox holds iff $t(C)\to t(D)$ is valid in multimodal $K$: both require
the pointwise implication at every world of every model. In each comparison the two sides range
over nonempty carriers in the same universe, and no individual names are needed.

## Depends on

- [Core ALC concepts](../alc-description-logic/concept.md)
- [ALC interpretations](../alc-description-logic/interpretation.md)
- [Concept satisfiability](../alc-description-logic/concept-satisfiable.md)
- [Subsumption](../alc-description-logic/is-subsumed-by.md)
- [Multimodal formulas and Kripke semantics](multimodal-formulas-and-kripke-semantics.md)

## Proof depends on

None.

## Sources

- F. Baader and C. Lutz, [*Description logic*](https://www.csc.liv.ac.uk/~frank/MLHandbook/13.pdf),
  in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007,
  Chapter 13, §1, p. 758: ALC as a syntactic variant of multimodal $K$. The chapter attributes
  the correspondence to K. Schild, *A correspondence theory for terminological logics: preliminary
  report*, IJCAI 1991.
- M. Krötzsch, F. Simančík and I. Horrocks, [*A description logic primer*](https://arxiv.org/abs/1201.4089v1),
  2012, §§4–5, Tables 1–2: syntax and interpretation of the concept constructors.
