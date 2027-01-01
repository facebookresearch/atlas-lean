# Bokov's axiom encoding a two-register Minsky program

Let $\mathcal M$ be a finite deterministic two-register Minsky program with nonnegative integer state labels. Use the configuration-code formulas $A_i^j,B_i^j,E_{s,m,n}$ and write $F_i^j,G_i^j$ for the key formulas evaluated at $(p,q)$. For a state label $s$, abbreviate $H_s=A_{3s+2}^0\wedge B_{3s+2}^0$ and $L_s=A_{3s+1}^0\vee B_{3s+1}^0$. For positive integers $i,j$, use the following instruction templates, with $*$ denoting the unrestricted register position. Inside each template, repeated conjunctions and disjunctions associate to the left.

$$
\begin{aligned}
\widehat E_{s,i,j}&=(H_s\wedge F_{i+1}^1\wedge G_{i+1}^1\wedge F_{j+1}^2\wedge G_{j+1}^2)\to(L_s\vee F_i^1\vee G_i^1\vee F_j^2\vee G_j^2),\\
\widehat E_{s,0,*}&=(H_s\wedge A_1^1\wedge B_1^1)\to(L_s\vee A_0^1\vee B_0^1\vee q),\\
\widehat E_{s,*,0}&=(H_s\wedge A_1^2\wedge B_1^2)\to(L_s\vee p\vee A_0^2\vee B_0^2),\\
\widehat E_{s,0,0}&=E_{s,0,0}.
\end{aligned}
$$

For an instruction $I$ at state $s$, let $t$ be its destination after an increment or a successful decrement, and $u$ its zero-branch destination when it is a decrement instruction. Define $\operatorname{Ax}(I)$ by the following cases:

- Increment register 1: $\widehat E_{t,2,1}\to\widehat E_{s,1,1}$.
- Increment register 2: $\widehat E_{t,1,2}\to\widehat E_{s,1,1}$.
- Decrement register 1 if positive, otherwise jump to $u$: $(\widehat E_{t,1,1}\to\widehat E_{s,2,1})\wedge(\widehat E_{u,0,*}\to\widehat E_{s,0,*})$.
- Decrement register 2 if positive, otherwise jump to $u$: $(\widehat E_{t,1,1}\to\widehat E_{s,1,2})\wedge(\widehat E_{u,*,0}\to\widehat E_{s,*,0})$.

The machine axiom $A_{\mathcal M}=\operatorname{Ax}(\mathcal M)$ is the conjunction of $\operatorname{Ax}(I)$ over all instructions of $\mathcal M$. For a syntactic convention take increasing instruction labels and right association, with $\bot\to\bot$ for the empty conjunction.

## Depends on

- [Bokov's three-variable configuration code](bokov-configuration-code.md)
- [Bokov's recursive key formulas](bokov-key-formulas.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

None.

## Sources

- Grigoriy V. Bokov, "On the number of variables in undecidable superintuitionistic propositional calculi", Logic Journal of the IGPL 24(5):774–791 (2016), doi:10.1093/jigpal/jzw018; arXiv:1504.03358v2, Section 3.5, p. 12 (instruction templates) and p. 14 (instruction formulas and their conjunction).
