# Test

A test over the registers $0, \dots, r-1$: a Boolean formula built from the constants
$\top$ and $\bot$ and the atoms $j^=$ and $j^{\neq}$ for each register $j$, with negation,
conjunction and disjunction. For a register valuation $\tau$ and the current datum $d$, the
atom $j^=$ says that register $j$ holds the current datum, $\tau(j) = d$, and $j^{\neq}$ says
that it does not, $\tau(j) \neq d$.
