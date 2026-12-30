# Totally ramified layers of the cyclotomic tower after a finite extension

This node is still to be broken down. Let $k$, $K_0 = W(k)[1/p]$, $\bar K$ and $(\varepsilon^{(n)})_{n \ge 0}$ be as in [Galois conjugates of uniformizers along the cyclotomic tower](conjugates-of-uniformizers-along-the-cyclotomic-tower.md), let $K_0^{\mathrm{cyc}} = \bigcup_n K_0(\varepsilon^{(n)})$, and let $M$ be a finite extension of $K_0^{\mathrm{cyc}}$ inside $\bar K$. Then there is a finite extension $L$ of $K_0$ inside $\bar K$ with $L K_0^{\mathrm{cyc}} = M$ such that $L$ and $M$ have the same residue field; equivalently, $L(\varepsilon^{(n)})/L$ is totally ramified for every $n \ge 0$.

## Depends on

- [Galois conjugates of uniformizers along the cyclotomic tower](conjugates-of-uniformizers-along-the-cyclotomic-tower.md), for $k$, $K_0$, $\bar K$ and the $\varepsilon^{(n)}$

## Proof depends on

- [A finite extension is algebraic and finitely generated](../../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finite-extension-algebraic-and-finitely-generated.md), for generators of $M$ over $K_0^{\mathrm{cyc}}$
- [Finitely many algebraic elements generate a finite extension](../../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finitely-generated-algebraic-extension-is-finite.md), for the initial choice of $L$ inside $M$
- [Stabilization of residue fields in the cyclotomic tower](stabilization-of-residue-fields-in-the-cyclotomic-tower.md), for the finite residue extension cited as item 1 under Sources
- the steps listed under Expansion
- [Finite unramified extensions with a prescribed residue field](../../../../discriminants-ramification/maximal-unramified-subextension/exists-is-finite-unramified-residue-fiel.md)
- [Maximal unramified subextension](../../../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md)
- [The fundamental identity for an extension of discrete valuation rings](../../../../../../RingTheory/ramification/totally-ramified-extensions-and-eisenstein-polyn/finrank-eq-ramification-idx-mul-finrank.md), for the criterion for total ramification in each finite layer

## Expansion

State and link the step that places the unramified lift inside $M$.
Let $L/K_0$ be finite with $L K_0^{\mathrm{cyc}} = M$, and let $L_n = L(\varepsilon^{(n)})$ be a layer with the same
residue field as $M$. Show that the inclusion of the maximal unramified subextension of $L_n/L$ into $L_n$ induces
an isomorphism on residue fields.

## Sources

- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, June 24, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: §13.3, p. 213, after Example 13.3.7, where the residue field of
  $L_\infty$ is that of a finite layer and so a finite extension of $k$ (for item 1 of the Expansion); §13.4, proof of
  Proposition 13.4.1, p. 216, which, for a finite extension $M$ of the cyclotomic extension written as $L_\infty$ with
  $L$ finite over $W(k)[1/p]$, arranges that $L$ has the same residue field as $L_\infty = M$, that is, that every layer
  $L_n/L$ is totally ramified.
- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §4.2, Lemma 4.11,
  p. 93, also for item 1 of the Expansion (the residue field of the cyclotomic extension of a finite extension $L$ is
  finite over that of $L$).
