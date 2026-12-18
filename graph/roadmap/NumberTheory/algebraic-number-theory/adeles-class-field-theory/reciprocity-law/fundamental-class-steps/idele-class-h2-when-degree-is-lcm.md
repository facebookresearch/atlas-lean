# The idèle-class H² when the degree is the lcm of the local degrees

Let $L/K$ be a finite Galois extension of number fields of degree $n$, with Galois group $G$ and idèle class
group $C_L = \mathbb{I}_L / L^\times$. For each place $v$ of $K$ choose a place $w$ of $L$ above $v$, let
$n_v = [L_w : K_v]$, let $n_0$ be the least common multiple of the $n_v$, and let
$\mathrm{inv}_v \colon \mathrm{Br}(L_w/K_v) = H^2(\mathrm{Gal}(L_w/K_v), L_w^\times) \to \mathbb{Q}/\mathbb{Z}$ be
the local invariant map. Through $H^2(G, \mathbb{I}_L) \cong \bigoplus_v \mathrm{Br}(L_w/K_v)$, let
$H^2(G, C_L)_0$ be the image of $\bigoplus_v \mathrm{Br}(L_w/K_v)$ in $H^2(G, C_L)$ under the map induced by
$\mathbb{I}_L \to C_L$. Then:

1. $(\beta_v) \mapsto \sum_v \mathrm{inv}_v(\beta_v)$ induces a surjective homomorphism
   $H^2(G, C_L)_0 \to \tfrac{1}{n_0}\mathbb{Z}/\mathbb{Z}$;
2. if $n = n_0$, in particular if $L/K$ is cyclic, this homomorphism is an isomorphism and
   $H^2(G, C_L)_0 = H^2(G, C_L)$.

Milne's proof. The cohomology sequence of $1 \to L^\times \to \mathbb{I}_L \to C_L \to 1$ contains the exact
segment $H^2(G, L^\times) \to H^2(G, \mathbb{I}_L) \to H^2(G, C_L)$, and the
[cohomology of the idèle group](../../cohomology-of-idele-classes/cohomology-of-the-idele-group.md) identifies
$H^2(G, \mathbb{I}_L)$ with $\bigoplus_v \mathrm{Br}(L_w/K_v)$. The local invariants of a class coming from
$H^2(G, L^\times)$ [sum to zero](../sum-of-local-invariants.md), so the sum of the invariants factors through
$H^2(G, C_L)_0$. Each $\mathrm{inv}_v$ maps $\mathrm{Br}(L_w/K_v)$ onto the subgroup
$\tfrac{1}{n_v}\mathbb{Z}/\mathbb{Z}$ of the cyclic group $\tfrac1n\mathbb{Z}/\mathbb{Z}$
([local class field theory](../../../../p-adic-numbers/local-class-field-theory-cohomology.md), its item 2), so the
image of the sum is $\tfrac{1}{n_0}\mathbb{Z}/\mathbb{Z}$, which gives item 1. The order of $H^2(G, C_L)$ divides
$n$ by the [second inequality](../../cohomology-of-idele-classes/second-inequality.md). If $n = n_0$, the
surjection of item 1 gives $n \le |H^2(G, C_L)_0| \le |H^2(G, C_L)| \le n$, which gives item 2. For cyclic
$L/K$, where $n = n_0$ by [the lcm of the local degrees](cyclic-degree-is-lcm-of-local-degrees.md), the order of
$H^2(G, C_L)$ is also the [Tate cohomology of the idèle classes of a cyclic extension](../../cohomology-of-idele-classes/cyclic-extension-tate-cohomology.md).

## Depends on

- [Topological idele class group](../../adeles-and-ideles/topological-idele-class-group.md)
- [Local class field theory: cohomology and the existence theorem](../../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the local invariant maps (its item 2)

## Proof depends on

- [Cohomology of the idèle group of a Galois extension](../../cohomology-of-idele-classes/cohomology-of-the-idele-group.md), in degree $2$
- [The local invariants of a global class in H² sum to zero](../sum-of-local-invariants.md)
- [Local class field theory: cohomology and the existence theorem](../../../../p-adic-numbers/local-class-field-theory-cohomology.md), for the image $\tfrac{1}{n_v}\mathbb{Z}/\mathbb{Z}$ of the local invariant map (its item 2)
- [Second inequality of global class field theory](../../cohomology-of-idele-classes/second-inequality.md), for the order of $H^2(G, C_L)$ dividing $n$ (its item 3)
- [Cyclic extensions have degree equal to the lcm of their local degrees](cyclic-degree-is-lcm-of-local-degrees.md), for the cyclic case
- [Tate cohomology of the idèle class group of a cyclic extension](../../cohomology-of-idele-classes/cyclic-extension-tate-cohomology.md), for the cyclic case

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Section VIII.4, the discussion before Lemma 4.1 (the
  diagram, the definition of $H^2(L/K)_0$ and items (a) and (b), pp. 239–240); Theorems VII.5.1 and VII.8.1 and
  Theorem III.2.1, which that discussion cites.
