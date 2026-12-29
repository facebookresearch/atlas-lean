# Direct product theorem for depth-$d$ formula size

Let $d\ge2$, and let $f:\{0,1\}^n\to\{0,1\}$ and $g:\{0,1\}^m\to\{0,1\}$ be Boolean functions, neither of which is constant. Define $h:\{0,1\}^n\times\{0,1\}^m\to\{0,1\}$ by $h(x,y)=f(x)\wedge g(y)$. Then the least sizes of [depth-$d$ formulas](depth-d-formula-size-and-ac0d-mcsp.md) whose top gate is an AND gate, respectively an OR gate, satisfy

$$
\mathrm{CC}_{\mathrm{AND}\circ\mathrm{AC}^0_{d-1}}(h)=\mathrm{CC}_{\mathrm{AND}\circ\mathrm{AC}^0_{d-1}}(f)+\mathrm{CC}_{\mathrm{AND}\circ\mathrm{AC}^0_{d-1}}(g)
$$

and

$$
\mathrm{CC}_{\mathrm{OR}\circ\mathrm{AC}^0_{d-1}}(h)\ge\mathrm{CC}_{\mathrm{OR}\circ\mathrm{AC}^0_{d-1}}(f)+\mathrm{CC}_{\mathrm{OR}\circ\mathrm{AC}^0_{d-1}}(g).
$$

## Depends on

- [Depth-$d$ formula size and the problem $(\mathrm{AC}^0_d)$-MCSP](depth-d-formula-size-and-ac0d-mcsp.md)

## Proof depends on

None.

## Sources

- Rahul Ilango, "Approaching MCSP from Above and Below: Hardness for a Conditional Variant and AC0[p]", *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, LIPIcs 151, paper 34, https://doi.org/10.4230/LIPIcs.ITCS.2020.34 (Lemma 2.3, stated there for $f$ and $g$ that are not the constant $0$ function, and its proof).
