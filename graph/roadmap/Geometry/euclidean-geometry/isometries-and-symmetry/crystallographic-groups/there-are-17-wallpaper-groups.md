# There are exactly 17 wallpaper groups

Call a group $G$ of isometries of the Euclidean
plane $\mathbb{R}^2$ crystallographic if it is discrete, meaning that for every point $x$ and
every $\varepsilon > 0$ only finitely many $g \in G$ satisfy
$\operatorname{dist}(g x, x) \le \varepsilon$, and it contains translations by two linearly
independent vectors. Call two such groups $G_1$ and $G_2$ affinely equivalent if some invertible
affine map $\varphi$ of $\mathbb{R}^2$ satisfies $\{\varphi g \varphi^{-1} : g \in G_1\} = G_2$.
Up to affine equivalence there are exactly $17$ crystallographic groups of the plane.

## Expansion

Derived here, not stated by the cited sources. **A point group need not lift to a subgroup.** In the complex plane let $r(z)=-z$, $f(z)=\bar z+(1+i)/2$, and $\Gamma=\langle r,f\rangle$. Then $f^2$ translates by $1$ and $(rf)^2$ translates by $-i$. Thus $\Gamma$ contains the square translation lattice $L=\mathbb Z+i\mathbb Z$. Its generators preserve $L$ by conjugation, since their linear parts are minus the identity and complex conjugation.

Modulo $L$, both generators and their product square to the identity. The quotient has at most four elements, and their four different linear parts show that it has exactly four. Hence $L$ is the **full** translation subgroup. In particular $\Gamma$ is discrete and cocompact. Although its point group is $C_2\times C_2$, the extension by $L$ does not split: every lift of complex conjugation is $z\mapsto\bar z+(1+i)/2+p+qi$ for integers $p,q$. Its square translates by the odd integer $1+2p$, so none of these lifts is an involution.

The horizontal half-step makes a difference. With $f_0(z)=\bar z+i/2$ instead, both $r$ and $f_0$ preserve the imaginary axis, and the only translations they generate are the integer multiples of $i$: $r^2=f_0^2=1$ and $(rf_0)^2$ translates by $-i$. That group lacks two independent translations and is **not** a wallpaper group, although its generators are those printed for the group $\Gamma_{15}$ in Paulin's list (see the Sources). The example illustrates the translation requirement, not a proof of the count of seventeen.

## Sources

- G. Pólya, 'Über die Analogie der Kristallsymmetrie in der Ebene', Z. Kristallogr. 60 (1924) 278–282; P. Niggli, 'Die Flächensymmetrien homogener Diskontinuen', Z. Kristallogr. 60 (1924) 283–298. Listed as §94 in O. Knill, *Some Fundamental Theorems in Mathematics* (https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Problem `wallpaper_groups_17` of the lean-eval benchmark.
- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*, lecture notes, Université Paris-Saclay, 2025–2026, [Theorem 5.11, p. 174](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=174): there are exactly $17$ isomorphism classes of crystallographic groups of the Euclidean plane, listed by generators; item (15) is printed as $\Gamma_{15}=\langle -\mathrm{id},\ z\mapsto \tfrac{i}{2}+\bar z\rangle$. The proof is referred to other texts.
