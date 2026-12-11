# Symbolic Kripke structure

The states are $n$-bit vectors, including the single empty
vector when $n=0$. A state is initial when `init` evaluates to true on its bits, and an atom $p$
is true there when `holds p` evaluates to true on the same bits. A transition is present when
`step` evaluates to true with left variables assigned the current state's bits and right variables
assigned the successor state's bits. No totality condition is imposed on the formulas. This is
the Boolean encoding following Definition 1 in Biere, Cimatti, Clarke, and Zhu, §3.
