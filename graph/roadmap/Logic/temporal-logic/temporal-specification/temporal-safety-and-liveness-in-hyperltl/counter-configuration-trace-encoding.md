# Trace encoding of counter configurations

Let $n$ be a positive integer and let $A=\{\ell_1,\ldots,\ell_n,c_1,c_2,t\}$ consist of distinct propositions, with $\ell_1,\ldots,\ell_n$ the instruction labels. Write $A^r=\{a^r:a\in A\}$ for two disjoint copies of $A$, indexed by $r\in\{1,2\}$. For a trace $w:\mathbb N\to 2^{A^1\cup A^2}$ with positions numbered from zero, define the $r$th projection by $w^r(k)=\{a\in A:a^r\in w(k)\}$ for $k\in\mathbb N$. The projection encodes $(\ell_i,v_1,v_2,d)$, with $1\le i\le n$ and $v_1,v_2,d\in\mathbb N$, if $\ell_i$ is the only instruction label in $w^r(0)$, $c_x$ occurs precisely at position $v_x$ for each $x\in\{1,2\}$, and $t$ occurs precisely at position $d$. Instruction labels at positive positions are unrestricted. A trace is a valid pair of encoded configurations if both projections encode configurations. The ordinary configuration of $(\ell_i,v_1,v_2,d)$ is the triple $(\ell_i,v_1,v_2)$, consisting of the instruction label and the two machine counter values. The fourth entry $d$ is the countdown.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding hyperproperties combined with functional specifications", LICS 2022, doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Appendix A, proof of Theorem 3.11.
