# Galois representations of polarized cuspidal pairs and local–global compatibility

Let $F$ be a totally real or imaginary CM number field, $F^+$ its maximal totally real
subfield and $c$ complex conjugation on $F$, the identity in the totally real case. Write
$G_K$ for the absolute Galois group of a field $K$. Fix an integer $n \geq 1$, a prime $\ell$
and a field isomorphism $\iota \colon \overline{\mathbb{Q}}_\ell \xrightarrow{\sim} \mathbb{C}$.
Let $(\pi,\chi)$ be a [regular algebraic cuspidal polarized pair of weight $a$](polarized-automorphic-pairs-and-weights.md)
for $\mathrm{GL}_n$ over $F$. Thus $\chi$ is a Hecke character of $F^+$; the weight is indexed
by complex embeddings of $F$ and uses the dual of the highest-weight representation.

The character $\chi$ is algebraic. Put $\mu = \epsilon_\ell^{1-n} r_{\ell,\iota}(\chi)$ on
$G_{F^+}$, where $\epsilon_\ell$ is the cyclotomic character and $r_{\ell,\iota}(\chi)$ is the
[Galois character of $\chi$](../adeles-class-field-theory/hecke-characters/galois-character-of-an-algebraic-hecke-character.md).
At a finite place $v$ let $\pi_v$ be the local component of $\pi$, let $q_v$ be the residue field
size and set

$$P_v = \mathrm{rec}_{F_v}\bigl(\pi_v \otimes |\det|_v^{(1-n)/2}\bigr).$$

Here $|\cdot|_v$ takes a uniformizer to $q_v^{-1}$, and $\mathrm{rec}_{F_v}$ is the local
Langlands correspondence normalized by geometric Frobenius in rank one.

**Theorem.** There exist a continuous semisimple representation
$r = r_{\ell,\iota}(\pi) \colon G_F \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ and an integer
$w$ with all the following properties. Write $r_v$ for the restriction to $G_{F_v}$ using
a place above $v$.

1. **Polarization.** The pair $(r,\mu)$ is totally odd and polarized. For every real place $u$
   of $F^+$, with complex conjugation $c_u \in G_{F^+}$, there is a nondegenerate symmetric
   bilinear form $B_u$ on $\overline{\mathbb{Q}}_\ell^n$ such that for all $g \in G_F$ and
   vectors $x,y$,

    $$B_u\bigl(r(g)x,r(c_u g c_u)y\bigr) = \mu(g) B_u(x,y).$$

    In the imaginary CM case one also has $\mu(c_u)=-1$.
2. **Away from $\ell$.** At every finite $v \nmid \ell$ one has
   $\iota\mathrm{WD}(r_v)^{F\text{-ss}} \cong P_v$, and these Weil–Deligne representations
   are pure of weight $w$.
3. **Hodge–Tate weights.** At every $v \mid \ell$, $r_v$ is de Rham. For each embedding
   $\tau \colon F \hookrightarrow \overline{\mathbb{Q}}_\ell$, use its induced place and the
   convention in which the cyclotomic character has weight $-1$. The following are multiset
   equalities:

    $$\mathrm{HT}_\tau(r) = \{a_{\iota\circ\tau,i} + n-i : 1 \leq i \leq n\},
    \qquad \mathrm{HT}_{\tau\circ c}(r) = \{w-h : h \in \mathrm{HT}_\tau(r)\}.$$

4. **At $\ell$.** If $v \mid \ell$ and $\pi_v$ has a nonzero Iwahori-fixed vector, then
   $\iota\mathrm{WD}(r_v)^{F\text{-ss}} \cong P_v$ and $r_v$ is semistable. If $\pi_v$ is
   unramified, $r_v$ is crystalline. Here the Iwahori is the subgroup of
   $\mathrm{GL}_n(\mathcal{O}_{F_v})$ upper triangular modulo the maximal ideal; unramified
   means having a nonzero vector fixed by all of $\mathrm{GL}_n(\mathcal{O}_{F_v})$.

In both comparisons $F\text{-ss}$ denotes Frobenius semisimplification and $\iota$ transports
coefficients to $\mathbb{C}$. Purity of weight $w$ for a complex Weil–Deligne representation
$(V,s,N)$ means that $V$ has an exhaustive separated increasing filtration $M_i$ indexed by
$\mathbb{Z}$, stable under the Weil group, with $NM_i \subseteq M_{i-2}$. For a Weil element
$\gamma$ above the $m$-th power of geometric Frobenius, each eigenvalue of $s(\gamma)$ on
$\operatorname{gr}_i^M V$ is algebraic and has absolute value $q_v^{im/2}$ under every
embedding of the number field it generates into $\mathbb{C}$.
For each $j \geq 0$, $N^j$ induces an isomorphism from $\operatorname{gr}_{w+j}^M V$ to
$\operatorname{gr}_{w-j}^M V$.

## Expansion

Separate the inputs identified in the paragraph following Theorem 2.1.1: the construction
and Hodge–Tate comparison, the sign of the polarization (including the twist for nontrivial
$\chi$), and the local compatibility and purity results. Distinguish compatibility away from
$\ell$ from the Iwahori-fixed case above $\ell$; the latter is the only case above $\ell$
used for the Weil–Deligne comparison in this theorem.

## Depends on

- [Polarized automorphic pairs and their weights](polarized-automorphic-pairs-and-weights.md)
- [Tensor product theorem for automorphic representations](../../../RepresentationTheory/automorphic-representations/automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for $\pi_v$
- [The ℓ-adic Galois character of an algebraic Hecke character](../adeles-class-field-theory/hecke-characters/galois-character-of-an-algebraic-hecke-character.md), for the multiplier
- [Cyclotomic character and Tate twists](cyclotomic-character/exists-cyclotomic-character-tate-twists.md)
- [Local Langlands correspondence for GLₙ](../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-p-adic-gl-n/local-langlands-correspondence-for-gl-n.md), for $\mathrm{rec}_{F_v}$
- [Borel–Casselman theorem on Iwahori-fixed vectors](../../../RepresentationTheory/reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/borel-casselman-theorem.md), for the Iwahori subgroup
- [Weil–Deligne representations](weil-deligne-representations/weil-deligne-representations.md), including Frobenius semisimplification
- [Weil–Deligne representation of an ℓ-adic representation](weil-deligne-representations/weil-deligne-representation-of-an-l-adic-representation.md), away from $\ell$
- [de Rham representations](fontaine-period-rings/p-adic-hodge-theory/de-rham-representations.md)
- [Hodge–Tate representations](fontaine-period-rings/p-adic-hodge-theory/hodge-tate-representations.md), for the weights at an embedding
- [Semistable and potentially semistable representations](fontaine-period-rings/p-adic-hodge-theory/semistable-representations.md)
- [Crystalline representations](fontaine-period-rings/p-adic-hodge-theory/crystalline-representations.md)
- [Weil–Deligne representation of a de Rham representation](fontaine-period-rings/p-adic-hodge-theory/weil-deligne-representation-of-a-de-rham-representation.md), above $\ell$

## Proof depends on

The construction, polarization and local comparison inputs listed under Expansion.

## Sources

- T. Barnet-Lamb, T. Gee, D. Geraghty and R. Taylor, *Potential automorphy and change of weight*,
  Ann. of Math. 179 (2014), 501–609, [arXiv:1010.2561v2](https://arxiv.org/abs/1010.2561v2),
  Notation, pp. 7–9 (local normalization, Hodge–Tate signs and characters), §1.3, p. 23
  (purity, before Lemma 1.3.6), §2.1, pp. 30–31 (total oddness, polarization, algebraicity
  of $\chi$ and weight), Theorem 2.1.1 (1)–(4), p. 32, and the first paragraph on p. 33
  (proof inputs and the restriction to Iwahori-fixed vectors above $\ell$).
