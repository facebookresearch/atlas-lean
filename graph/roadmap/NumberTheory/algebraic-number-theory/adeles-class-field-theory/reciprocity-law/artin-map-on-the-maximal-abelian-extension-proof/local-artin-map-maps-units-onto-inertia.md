# The local Artin map maps the units onto the inertia subgroup

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, with ring of integers $\mathcal{O}_K$,
fix a separable closure of $K$, let $K^{\mathrm{ur}} \subseteq K^{\mathrm{ab}}$ be the maximal unramified and
the maximal abelian extensions of $K$ in it, and let
$\mathrm{rec}_K \colon K^\times \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$ be the
[local Artin map](../../../../p-adic-numbers/local-class-field-theory.md) of $K$. Then $\mathrm{rec}_K$
restricts to an isomorphism of profinite groups from $\mathcal{O}_K^\times$ onto
$\mathrm{Gal}(K^{\mathrm{ab}}/K^{\mathrm{ur}})$, the inertia subgroup of $\mathrm{Gal}(K^{\mathrm{ab}}/K)$.

## Proof

Sutherland's argument (Lecture 27, Theorem 27.9 and the paragraphs after it). The Galois group
$\mathrm{Gal}(K^{\mathrm{ab}}/K)$ is the inverse limit of the groups $\mathrm{Gal}(L/K)$, and by the local
existence theorem the profinite completion $\widehat{K^\times}$ is the inverse limit of the quotients
$K^\times / \mathrm{Nm}_{L/K}(L^\times)$, both over the finite abelian extensions $L/K$. The local
reciprocity isomorphisms $K^\times / \mathrm{Nm}_{L/K}(L^\times) \to \mathrm{Gal}(L/K)$ are compatible with
the inclusions of these extensions, so $\mathrm{rec}_K$ induces an isomorphism of profinite groups
$\widehat{\mathrm{rec}}_K \colon \widehat{K^\times} \to \mathrm{Gal}(K^{\mathrm{ab}}/K)$.

A uniformizer $\pi$ of $K$ gives the isomorphism $K^\times \to \mathcal{O}_K^\times \times \mathbb{Z}$,
$x \mapsto (x / \pi^{v(x)}, v(x))$. The group $\mathcal{O}_K^\times$ is compact and totally disconnected,
hence profinite and isomorphic to its own profinite completion, so taking profinite completions gives
$\widehat{K^\times} \simeq \mathcal{O}_K^\times \times \widehat{\mathbb{Z}}$. This gives a commutative diagram
of exact sequences of topological groups, with top row
$1 \to \mathcal{O}_K^\times \to K^\times \xrightarrow{v} \mathbb{Z} \to 0$ and bottom row
$1 \to \mathrm{Gal}(K^{\mathrm{ab}}/K^{\mathrm{ur}}) \to \mathrm{Gal}(K^{\mathrm{ab}}/K) \to \mathrm{Gal}(K^{\mathrm{ur}}/K) \to 1$,
the profinite completion of the top row, whose middle vertical map is $\mathrm{rec}_K$, whose left vertical
map is its restriction to $\mathcal{O}_K^\times$, an isomorphism onto
$\mathrm{Gal}(K^{\mathrm{ab}}/K^{\mathrm{ur}})$, and whose right vertical map is
$\mathbb{Z} \hookrightarrow \widehat{\mathbb{Z}} \simeq \mathrm{Gal}(\overline{\mathbb{F}}_q/\mathbb{F}_q) \simeq \mathrm{Gal}(K^{\mathrm{ur}}/K)$,
sending $1$ to the Frobenius element. The group $\mathrm{Gal}(K^{\mathrm{ab}}/K^{\mathrm{ur}})$ is the inertia
subgroup of $\mathrm{Gal}(K^{\mathrm{ab}}/K)$.

## Depends on

- [Local class field theory: the local Artin map](../../../../p-adic-numbers/local-class-field-theory.md)

## Proof depends on

- [Local class field theory: cohomology and the existence theorem](../../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the local existence theorem

## Sources

- A. V. Sutherland, *Number Theory I* (MIT 18.785, Fall 2021), Lecture 27, "Local class field theory",
  <https://math.mit.edu/classes/18.785/2021fa/LectureNotes27.pdf>: Theorem 27.9 (Main Theorem of Local
  Class Field Theory) with its proof, pp. 5–6; the isomorphism
  $\widehat{K^\times} \simeq \mathcal{O}_K^\times \times \widehat{\mathbb{Z}}$ and the diagram of exact
  sequences after it, p. 6; "The group $\mathrm{Gal}(K^{\mathrm{ab}}/K^{\mathrm{unr}}) \simeq \mathcal{O}_K^\times$
  corresponds to the inertia subgroup of $\mathrm{Gal}(K^{\mathrm{ab}}/K)$", p. 7. Sutherland states these
  for every non-archimedean local field.

## Remarks

See also on main: [Local class field theory: the local Artin map](../../../../p-adic-numbers/local-class-field-theory.md), where every unit acts trivially on $K^{\mathrm{ur}}$, and [The global Artin map at unramified places](../artin-map-at-unramified-places.md).
