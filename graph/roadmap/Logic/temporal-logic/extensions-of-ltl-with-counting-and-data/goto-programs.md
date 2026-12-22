# GOTO programs with increment, reset, and equality jumps

A GOTO program has an ordered list of distinct locations $\ell_0,\ldots,\ell_m$ and distinct registers $v_0,\ldots,v_n$ taking values in $\mathbb N_0=\{0,1,2,\ldots\}$, where $m,n\ge 0$. On input $a\in\mathbb N_0$, execution begins at $\ell_0$ with $v_0=a$ and all other registers zero. The location $\ell_m$ halts and has no instruction. Each $\ell_j$ with $0\le j<m$ carries one of three instructions: increment $v_r$ and proceed to $\ell_{j+1}$; reset $v_r$ to zero and proceed to $\ell_{j+1}$; or jump to $\ell_s$ if $v_r=v_t$ and proceed to $\ell_{j+1}$ otherwise. Register indices range from $0$ to $n$ and jump targets from $0$ to $m$. Registers not assigned by an instruction keep their values.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bernd Finkbeiner, Philippe Heim and Noemi Passing, "Temporal Stream Logic modulo Theories", FoSSaCS (2022), doi:10.1007/978-3-030-99253-8_17; full version arXiv:2104.14988v2, Appendix C, Definition 5, p. 30, and input initialization, p. 32.
