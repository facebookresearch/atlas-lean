# Fundamental intervals of reversed and extended strings

Let $a = (a_1, \ldots, a_n)$ be a
finite string of positive integers with convergent matrix
$C(a) = \begin{pmatrix} p' & p \\ q' & q \end{pmatrix}$, let $t \ge 1$ be an integer, write
$\overleftarrow{a} = (a_n, \ldots, a_1)$ for the reversed string, and for real numbers $x$ and $y$
let $\langle x, y \rangle$ be $[x, y)$ if $x < y$ and $(y, x]$ otherwise. Write $I(b)$ for the
fundamental interval of a string $b$, and set $u = (p' + tp)/(q' + tq)$, $v = q/(p + tq)$ and
$w = q/(q' + tq)$. Then each of the following equalities holds up to a set of Lebesgue measure
zero:
(i) $I(\overleftarrow{a}) = \langle q'/q, \; q'/q + (-1)^n / (q(p + q)) \rangle$;
(ii) $I(a_1, \ldots, a_n, t) = \langle u, \; u + (-1)^{n+1} / ((q' + tq)(q' + (t + 1)q)) \rangle$;
(iii) $I(t, a_1, \ldots, a_n) = \langle v, \; v + (-1)^{n+1} / ((p + tq)(p' + p + t(q' + q)))
\rangle$;
(iv) $I(t, a_n, \ldots, a_1) = \langle w, \; w + (-1)^{n+1} / ((q' + tq)(p' + q' + t(p + q)))
\rangle$.

## Notes

**Worked application: the next large digit.** Use ordinary continued fractions on the irrationals in $(0,1)$ and write $m$ for length. Fix a prefix $a$ and an integer $k\ge 1$. The event that the next digit is at least $k$ is the disjoint union of the children $I(a,t)$ for $t\ge k$, up to rational endpoints. By (ii) their lengths telescope:

$$
\sum_{t=k}^{\infty} m(I(a,t))
=\frac1q\sum_{t=k}^{\infty}\left(\frac1{q'+tq}-\frac1{q'+(t+1)q}\right)
=\frac1{q(q'+kq)}.
$$

Taking $k=1$ gives the whole prefix length. Dividing by it, the conditional proportion is $(1+r)/(k+r)$ with $r=q'/q\in[0,1]$. Thus it lies between $1/k$ and $2/k$, uniformly in the prefix. For the empty prefix the proportion is $1/k$, the length of $(0,1/k)$.

The following dichotomy is the Borel–Bernstein theorem for ordinary continued-fraction partial quotients. Fix nondecreasing positive integer thresholds $k_n$. Summing the upper bound over prefixes of length $n-1$ gives $m\{a_n\ge k_n\}\le 2/k_n$. If $\sum_n 1/k_n$ converges, the tail union bound gives only finitely many hits almost everywhere. If it diverges, fix $N$. The set missing every threshold from $N$ through $n-1$ is a union of depth-$(n-1)$ cylinders. At least a fraction $1/k_n$ of each such cylinder hits at step $n$. The mass still missing after step $M\ge N$ is therefore at most $\prod_{n=N}^{M}(1-1/k_n)\le \exp(-\sum_{n=N}^{M}1/k_n)$, which tends to zero. For each $N$, missing all thresholds from $N$ onwards is thus a null event. Their countable union is the event of only finitely many hits, so there are infinitely many hits almost everywhere. No independence of digits is assumed.

The Gauss density $1/((1+x)\log 2)$ is bounded above and away from zero on $(0,1)$, so these null and conull conclusions also hold for Gauss probability. The conditional proportion computed from (ii) is a **length** ratio: changing to Gauss probability weights both intervals by this nonconstant density and need not preserve that ratio.

## Sources

- Shreyas Singh, Zhuo Zhang and AJ Hildebrand, *An Elementary Characterization of the Gauss-Kuzmin Measure in the Theory of Continued Fractions*, INTEGERS 25 (2025), Article A89, Lemma 2.4.
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*, §6.3.3, Proposition 6.9 (“Théorème de Borel-Bernstein”), p. 51; proof, pp. 51–52](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=51). Proposition 6.9 states the moving-threshold dichotomy for Lebesgue measure, as the theorem of Borel and Bernstein. Their proof uses the invariant Gauss law and the cylinder bounds of Lemma 6.8 (§6.3.2, pp. 50–51). The worked application instead telescopes the lengths in (ii) and applies the avoidance estimate directly to Lebesgue measure.
- For the surrounding cylinder and filtration results, see the [Tau Ceti roadmap, *Probabilistic, metric and ergodic number theory*, §§4.5–4.7](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/ProbabilisticAndMetricNumberTheory/README.md#L5650-L5658). Its conditional expectation on a cylinder is the proportion of that cylinder occupied by the event.
