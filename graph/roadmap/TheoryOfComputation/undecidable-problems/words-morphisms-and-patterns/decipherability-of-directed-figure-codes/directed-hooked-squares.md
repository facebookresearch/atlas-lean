# Directed hooked squares

Fix an integer $h\geq 1$, hook heights $1\leq h_N,h_E,h_S,h_W\leq h$, and start and end sides $b,e\in\{N,E,S,W\}$. Moczurad's directed hooked square is a directed figure over the one-letter alphabet $\{a\}$. Write $r=h+2$, $R=h+3$, and let $N,E,S,W$ also denote the corresponding unit vectors in the integer grid. The start point is $rb$, the end point is $Re$, and every cell is labeled $a$.

Begin with the grid square $B=[-r,r]^2\cap\mathbb Z^2$. For each side $s$, remove the cells $H_s^-$ and add the cells $H_s^+$ in the table. Here $[u,v]$ denotes the inclusive integer interval, and $t=h_s$ in each row. The domain is $(B\setminus\bigcup_s H_s^-)\cup\bigcup_s H_s^+$.

| Side $s$ | Dent $H_s^-$ | Hook $H_s^+$ |
| --- | --- | --- |
| North | $(\{-1\}\times[r-t,r])\cup\{(0,r-t)\}$ | $(\{1\}\times[R,R+t])\cup\{(0,R+t)\}$ |
| East | $([r-t,r]\times\{1\})\cup\{(r-t,0)\}$ | $([R,R+t]\times\{-1\})\cup\{(R+t,0)\}$ |
| South | $(\{1\}\times[-r,-r+t])\cup\{(0,-r+t)\}$ | $(\{-1\}\times[-R-t,-R])\cup\{(0,-R-t)\}$ |
| West | $([-r,-r+t]\times\{-1\})\cup\{(-r+t,0)\}$ | $([-R-t,-R]\times\{1\})\cup\{(-R-t,0)\}$ |

## Depends on

- [Directed figures and decipherable directed figure codes](directed-figures-and-decipherable-directed-figur.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- Włodzimierz Moczurad, [“Decidability of multiset, set and numerically decipherable directed figure codes”](https://doi.org/10.23638/DMTCS-19-1-11), *DMTCS* 19(1), no. 11 (2017), §4.2, pp. 17–18, definition preceding Figure 7.
