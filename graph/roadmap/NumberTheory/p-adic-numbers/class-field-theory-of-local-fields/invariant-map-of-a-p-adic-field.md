# Invariant map of a finite extension of the p-adic numbers

Let $K$ be a finite extension of $\mathbb{Q}_p$, with algebraic closure $K^{\mathrm{al}}$ and maximal unramified
extension $K^{\mathrm{un}}$, and write $H^2(L/K) = H^2(\mathrm{Gal}(L/K), L^\times)$ for a Galois extension $L/K$,
in continuous cohomology. Then:

1. there is a canonical isomorphism $\mathrm{inv}_K \colon H^2(K^{\mathrm{al}}/K) \to \mathbb{Q}/\mathbb{Z}$, and inflation
   $H^2(K^{\mathrm{un}}/K) \to H^2(K^{\mathrm{al}}/K)$ is an isomorphism;
2. for every finite Galois extension $L/K$ of degree $n$, $\mathrm{inv}_K$ maps the subgroup $H^2(L/K)$, the kernel
   of restriction to $H^2(K^{\mathrm{al}}/L)$, isomorphically onto $\tfrac1n\mathbb{Z}/\mathbb{Z}$, giving
   $\mathrm{inv}_{L/K} \colon H^2(L/K) \to \tfrac1n\mathbb{Z}/\mathbb{Z}$; in particular $H^2(L/K)$ is cyclic of order $n$;
3. for every finite extension $L/K$, $\mathrm{inv}_L \circ \mathrm{Res} = [L : K] \cdot \mathrm{inv}_K$ and
   $\mathrm{inv}_K \circ \mathrm{Cor} = \mathrm{inv}_L$;
4. for $L/K$ cyclic of degree $n$, the Herbrand quotients are $h(U_L) = 1$ and $h(L^\times) = n$.

Milne's proof. For $L/K$ unramified with group $G$, the units have trivial cohomology
([cohomology of the units of an unramified extension](units-of-an-unramified-extension.md)), so the valuation
gives $H^2(G, L^\times) \cong H^2(G, \mathbb{Z})$; the connecting map of $0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0$
gives $H^2(G, \mathbb{Z}) \cong \mathrm{Hom}(G, \mathbb{Q}/\mathbb{Z})$, and evaluation at the Frobenius element gives
the invariant map $H^2(L/K) \to \tfrac{1}{[L:K]}\mathbb{Z}/\mathbb{Z}$, compatible with inflation; this defines
$\mathrm{inv}_K$ on $H^2(K^{\mathrm{un}}/K)$ (Theorem III.1.7). Comparing valuations, cocycles and Frobenius elements
shows that restriction to a finite extension of degree $n = ef$ multiplies the unramified invariant by $n$
(Proposition III.1.8), so $H^2(L/K)$ contains $\tfrac1n\mathbb{Z}/\mathbb{Z}$ for $L/K$ Galois of degree $n$
(Lemma III.2.2). For the reverse bound, a normal basis gives an open $G$-stable subgroup of $\mathcal{O}_L$ with
trivial cohomology, and the [exponential](../p-adic-exponential.md) carries a small multiple of it onto an open
subgroup $V$ of $U_L$ with trivial cohomology (Lemmas III.2.3–2.4); $U_L/V$ is finite, so $h(U_L) = 1$ and
$h(L^\times) = h(\mathbb{Z}) = n$ for cyclic $L/K$ (Lemma III.2.5), whence $|H^2(L/K)| = n$ for cyclic $L/K$ by
Hilbert's Theorem 90. Induction along a Galois subextension, the Galois groups of local fields being solvable,
and the inflation–restriction sequence give $|H^2(L/K)| \le n$ in general (Lemma III.2.6). So every $H^2(L/K)$
lies in $H^2(K^{\mathrm{un}}/K)$, which proves items 1 and 2 (the proof of Theorem III.2.1); item 3 is (29)–(30),
using $\mathrm{Cor} \circ \mathrm{Res} = [L : K]$.

## Depends on

- [Herbrand quotient](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/herbrand-quotient.md), for item 4
- [Cohomology of a profinite group with discrete coefficients](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for $H^2(K^{\mathrm{al}}/K)$ and $H^2(K^{\mathrm{un}}/K)$
- [Restriction, corestriction, inflation and Tate's theorem in group cohomology](../../../RepresentationTheory/group-cohomology/restriction-corestriction-inflation-and-tate-s-theorem.md), for restriction, corestriction and inflation (its items 1 and 2)

## Proof depends on

- [Cohomology of the units of an unramified extension of local fields](units-of-an-unramified-extension.md), for the unramified invariant map
- [The p-adic exponential on a neighbourhood of zero](../p-adic-exponential.md), for an open subgroup of $U_L$ with trivial cohomology (Milne's Lemma III.2.4, proved there in characteristic $0$)
- [Herbrand quotients agree across a map with finite kernel and cokernel](../../../RepresentationTheory/group-cohomology/tate-cohomology-and-the-herbrand-quotient/herbrand-quotient-finite-kernel-cokernel.md), for $h(U_L) = h(V) = 1$
- [Hilbert's Theorem 90 for the multiplicative group](../../../FieldTheory/galois-theory/multiplicative-hilbert-s-theorem-90.md), for $H^1(G, L^\times) = 0$
- [Cohomology as a direct limit over finite quotients](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-as-a-direct-limit-over-finite-quotients.md), for $H^2(K^{\mathrm{al}}/K)$ as the union of the $H^2(L/K)$

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Theorem III.1.7 and Proposition III.1.8 with the
  discussion before them and their proofs (pp. 99–101); Theorem III.2.1 with Lemmas III.2.2–2.6 and the
  proofs (pp. 103–105), Lemma III.2.4 being proved there for characteristic $0$ only (footnote 2 refers to Serre
  for characteristic $p$); equations (29) and (30) and the paragraph between them (p. 105).
