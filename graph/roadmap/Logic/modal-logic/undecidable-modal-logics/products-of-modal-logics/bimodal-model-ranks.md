# Horizontal and vertical ranks in a bimodal model

In a bimodal Kripke model $M$ with frame $(W,R_1,R_2)$, fix distinct propositional variables $h$ and $v$, and put $p_1=h$ and $p_2=v$. For $i=1,2$, define $x\overline{R}_i^M y$ to hold if there exists $z \in W$ with $xR_i z$ such that $p_i$ is true at exactly one of $x,z$, and $z=y$ or $zR_i y$.

The horizontal rank $\mathrm{hr}_M(x)$ is the greatest length of a finite $\overline{R}_1^M$-path starting at $x$ if such a greatest length exists, and $\infty$ otherwise. The vertical rank $\mathrm{vr}_M(x)$ is defined using $\overline{R}_2^M$ instead. Length counts relation steps, including a path of length zero; the paths are not required to pass through distinct clusters or worlds.

## Depends on

- [Products and commutators of modal logics](products-and-commutators-of-modal-logics.md): bimodal frames and formulas.
- [Kripke model](../../kripke-semantics/kripke-model.md): truth of an atom is given by its valuation.

## Proof depends on

None.

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf): §3, pp. 5–6, equations (2)–(5) and the example just after (5); §4, p. 9 (ranks as $\overline{\Diamond}^{=n}\top$, counted in steps).
