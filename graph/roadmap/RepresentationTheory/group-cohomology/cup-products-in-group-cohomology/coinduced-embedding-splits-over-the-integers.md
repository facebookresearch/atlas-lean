# The coinduced embedding splits over the integers

Let $G$ be a group and $M$ a $G$-module, let $M_*$ be the $G$-module of all maps $\varphi \colon G \to M$, with
$(g\varphi)(x) = \varphi(xg)$, and let $M \to M_*$ be the $G$-homomorphism $m \mapsto \varphi_m$, $\varphi_m(g) = gm$,
with cokernel $M_\dagger$. Then the exact sequence

$$0 \to M \to M_* \to M_\dagger \to 0$$

is split as a sequence of abelian groups: $M_* \cong M \oplus M_\dagger$ as abelian groups. Consequently, for every
$G$-module $N$, the sequence $0 \to M \otimes N \to M_* \otimes N \to M_\dagger \otimes N \to 0$ is exact.

Milne's proof: the map $s \colon M_* \to M$, $s(\varphi) = \varphi(1_G)$, is a homomorphism of abelian groups with
$s(\varphi_m) = m$, so $M_* = \operatorname{Ker}(1 - s) \oplus \operatorname{Ker}(s) \cong M \oplus M_\dagger$ as
abelian groups. A sequence split over $\mathbb{Z}$ stays exact after tensoring over $\mathbb{Z}$.

## Depends on

- [Tate cohomology groups of a finite group](../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md), for $G$-modules

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Chapter II, §1, Lemma 1.37 with its proof (p. 72), the
  sequence (15) of p. 62, and the remark in the proof of Proposition 1.38 (p. 73) that it remains exact when
  tensored over $\mathbb{Z}$ with a $G$-module.
