# The six-register update for a counter-machine transition

Let a two-counter machine have numbered states $1,\ldots,n$, with initial configuration $(1,0,0)$. Its transition words are ranked trees: the bottom symbol $\bot$ has rank zero, and each entry $e:(i,b_1,b_2)\mapsto(j,d_1,d_2)$ of its table is a unary symbol. The entries are read from $\bot$ outward. The simulator has one state and six registers in $\mathbb Q[x]$: the state number $q$, counters $c_1,c_2$, the number $t$ of letters read, a zero-test polynomial $Z$, and a witness $w$. Numbers are stored as constant polynomials. At $\bot$ the configuration registers encode $(1,0,0)$, the step count is zero, the zero-test polynomial is the empty product, and the witness for the empty run is nonzero.

For state $i$ put

$$
P_i(x)=\prod_{\substack{1\le h\le n\\h\ne i}}(x-h).
$$

Reading $e$ sets $q'=j$, $c'_1=c_1+d_1$, $c'_2=c_2+d_2$, and

$$
t'=t+1,\qquad Z'=Z\cdot(x-t-1),\qquad w'=w\,(P_i\circ q)\,T_1T_2.
$$

For $k=1,2$, use $T_k=c_k$ when $b_k=1$ and $T_k=Z\circ c_k$ when $b_k=0$. The symbol $\circ$ denotes polynomial substitution. All right-hand sides use the old registers, including $Z$ and $t$.

## Depends on

- [Two-counter machines with a total zero-test table](zero-tested-two-counter-table.md)
- [Bottom-up register automata over an algebra](bottom-up-register-automata-over-an-algebra.md)
- [The polynomial composition algebra](composition-algebra.md)

## Proof depends on

None.

## Sources

- A. Boiret, R. Piórkowski and J. Schmude, [“Reducing Transducer Equivalence to Register Automata Problems Solved by ‘Hilbert Method’”](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48), FSTTCS 2018, §4, pp. 48:12–48:13, the construction after Definition 18 and the simultaneous assignments preceding Lemma 19.
