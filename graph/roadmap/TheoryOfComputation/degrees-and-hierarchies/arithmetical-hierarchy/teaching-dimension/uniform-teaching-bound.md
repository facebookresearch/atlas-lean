# Finite teaching dimension of a uniformly c.e. family is Σ⁰₅-complete

Fix an acceptable numbering $(W_e)_{e\in\mathbb N}$ of the computably enumerable sets and a computable pairing function. Write $L^e_j=\{x:\langle j,x\rangle\in W_e\}$ and $\mathcal L_e=\{L^e_j:j\in\mathbb N\}$; equal columns represent one member.

The index set $I_{\mathrm{TD}}=\{e:\mathrm{TD}(\mathcal L_e)<\infty\}$ is $\Sigma^0_5$-complete. Here one number bounds the size of a labelled teaching sample for **every** member, with each sample distinguishing its target from all other distinct members. Completeness is under total computable many-one reductions: the set belongs to $\Sigma^0_5$, and for every $A\in \Sigma^0_5$ there is a total computable $f$ with $x\in A$ if and only if $f(x)$ belongs to the indicated set.

## Proof idea

Membership has the form $\exists d\ge 1\;\forall j\;(\langle e,j,d\rangle\in\mathrm{TDDP})$, where the inner test is $\Sigma^0_3$. For hardness, the source starts from an arbitrary $\Sigma^0_5$ predicate $P$. It chooses c.e. indices $g(e,a,b)$ so that a true instance has some $a$ with $W_{g(e,a,b)}$ cofinite for every $b$, while on a false instance, for each $a$ almost every $b$ gives a coinfinite set. The construction uses cofinite sets with complement of size $a$, together with other cofinite sets selected by approximations to the complement of $W_{g(e,a,b)}$. It joins these into tagged rows of a single uniformly c.e. family, giving a computable reduction to a uniform teaching bound.

## Depends on

- [Coding uniformly computably enumerable families](columns.md)
- [Teaching sets and teaching dimension](labelled-teaching-dimension.md)
- [The arithmetical class $\Sigma^0_n$](../is-sigma.md)

## Proof depends on

- [A positive numerical bound on ordinary teaching dimension is a Σ⁰₃ condition](bounded-column-dimension.md)
- [A cofiniteness normal form for a Σ⁰₅ predicate](cofiniteness-normal-form.md)
- [Parametrized s-m-n theorem](../../../computability/exists-computable-code.md)

## Sources

- A. A. Beros, Z. Gao and S. Zilles, [“Classifying the Arithmetical Complexity of Teaching Models”](https://doi.org/10.1007/978-3-319-46379-7_10), *Algorithmic Learning Theory* (ALT 2016), LNCS 9925, pp. 145–160. Locators refer to [arXiv:1610.08590v1](https://arxiv.org/abs/1610.08590v1): §3, index set (ii), and Theorem 15 and its proof.
