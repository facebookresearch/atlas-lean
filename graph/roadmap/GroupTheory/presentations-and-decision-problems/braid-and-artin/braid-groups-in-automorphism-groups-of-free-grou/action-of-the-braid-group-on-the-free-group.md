# Artin's action of the braid group on the free group

Let $n\ge2$, let $B_n$ be the [braid group](../endomorphisms-of-braid-groups/braid-group.md) with the generators $\sigma_1,\dots,\sigma_{n-1}$, and let $F_n$ be the free group with the basis $y_1,\dots,y_n$. There is a homomorphism $B_n\to\operatorname{Aut}(F_n)$ with

$$
\sigma_i(y_i)=y_iy_{i+1}y_i^{-1},\qquad\sigma_i(y_{i+1})=y_i,\qquad\sigma_i(y_j)=y_j\quad(j\ne i,i+1).
$$

A product $\beta\beta'$ acts by first applying $\beta'$ and then $\beta$. Under this action

- $\sigma_i^2$ conjugates $y_i$ and $y_{i+1}$ by $y_iy_{i+1}$, that is, $\sigma_i^2(y_j)=(y_iy_{i+1})\,y_j\,(y_iy_{i+1})^{-1}$ for $j=i,i+1$, and it fixes the other $y_j$;
- for $n\ge3$ and $i\le n-2$, $(\sigma_i\sigma_{i+1}\sigma_i)^2$ conjugates $y_i,y_{i+1},y_{i+2}$ by $y_iy_{i+1}y_{i+2}$, and it fixes the other $y_j$.

## Depends on

- [Braid group on $n$ strands](../endomorphisms-of-braid-groups/braid-group.md)
- [Universal property of the free group on a set](../../../free-groups/reduced-words-and-normal-forms/universal-property-of-free-groups.md), for automorphisms given on a basis

## Proof depends on

- [Homomorphisms out of a presented group (von Dyck's theorem)](../../finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- `MathlibExt.GroupTheory.BraidGroup.rho (n - 1)` and `rho_s`, the action with the inverse generators, on a free group with a countable basis

## Expansion

That the action is faithful, a theorem of Artin, is a statement for a page of its own.

- Source check: find the formulas in a textbook on braid groups, and cite an exact locator. Texts differ in the choice of the generators and in the order of composition.

## Sources

- The formulas are classical and due to Artin; no place is cited here yet. The proof given with this page is written out here.
