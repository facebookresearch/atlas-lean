# Sensitivity is a $\Pi^0_2$ property for one-dimensional cellular automata

Under any fixed computable coding of finite state sets, neighborhoods and local rules, the set $\mathcal S_{ens}^{(1)}$ of one-dimensional cellular automata that are sensitive to initial conditions belongs to the arithmetical class $\Pi^0_2$.

For an automaton $F$ of radius $r$, a finite word $u$ and a time bound $t$, let $R_F(u,t)$ say that for every $t'\le t$ and every two configurations $x,y$ having $u$ in their center,

$$
|z|\le r \quad\Longrightarrow\quad F^{t'}(x)(z)=F^{t'}(y)(z).
$$

The predicate $R_F$ is computable: up to time $t$ the test reads only a finite central part of the initial configurations, of width determined by $2r(t+1)$. By the [blocking-word characterization](blocking-words-characterize-one-dimensional-sensitivity.md),

$$
F\in\mathcal S_{ens}^{(1)} \quad\Longleftrightarrow\quad \forall u\,\exists t\,\neg R_F(u,t),
$$

which is a $\Pi^0_2$ definition.

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Blocking words characterize one-dimensional sensitivity](blocking-words-characterize-one-dimensional-sensitivity.md)

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Proposition 11 and its proof.
