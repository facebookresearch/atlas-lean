# Changing the uniformizer of a Lubin–Tate formal group

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, with ring of integers $A$. Take
uniformizers $\pi$ and $\varpi=u\pi$, where $u\in A^\times$. For $q=|A/(\pi)|$, let $f,g\in A[[T]]$
both reduce to $T^q$ modulo $\pi$, with $f(T)\equiv\pi T\pmod{T^2}$ and
$g(T)\equiv\varpi T\pmod{T^2}$. Write $F_f,F_g$ for their Lubin–Tate formal groups and
$[a]_f,[a]_g$ for the action of $a\in A$. Let $B$ be the valuation ring of the completion of the
maximal unramified extension of $K$, and let $\sigma$ be arithmetic Frobenius extended to $B$.

There is an isomorphism $\theta:F_f\to F_g$ over $B$ with linear term $\varepsilon T$ for some
$\varepsilon\in B^\times$ satisfying $\sigma(\varepsilon)=u\varepsilon$, such that

$$
\theta\circ[a]_f=[a]_g\circ\theta\quad(a\in A),\qquad
\sigma(\theta)=\theta\circ[u]_f.
$$

Here $\sigma(\theta)$ means applying $\sigma$ to each coefficient of $\theta$, leaving $T$ fixed.

## Depends on

- [The Lubin–Tate formal group and its scalar action](lubin-tate-formal-group.md)
- [Isomorphism of formal group laws](../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/homomorphisms-and-isomorphisms-of-formal-group-l/law-iso.md)
- [Completion of the maximal unramified extension](../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/sen-theory/ramification-estimates-for-z-p-extensions/completed-unramified-base-change/completion-of-the-maximal-unramified-extension.md), for the coefficient ring $B$
- [Existence and uniqueness of the Frobenius element under trivial inertia](../../../RingTheory/ramification/frobenius-elements/frobenius-elements-under-trivial-inertia/exists-unique-of-inertia-eq-bot.md), for the Frobenius on finite unramified extensions

## Proof depends on

- [The Frobenius equation on units of the completed unramified extension](frobenius-equation-on-units.md), for the linear coefficient
- [Lifting a linear form between Lubin–Tate series](lubin-tate-lifting.md), with Frobenius on the coefficients over the completed maximal unramified extension

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  Proposition I.3.10(a)–(d), p. 40, and Step 2 of its proof, p. 42.
- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), Lemma 3.4 and Proposition 3.5 over the completed maximal unramified extension,
  Corollary 3.7(ii), Proposition 4.8 and the proof of Corollary 4.9, for the isomorphism and
  Frobenius action. The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse*
  17(2) (arXiv:math/0606108v2, listing read 2026-12-19).
