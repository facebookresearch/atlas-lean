# Uniform halting for unary Turing machines

Here *unary* means that the tape alphabet is $\{0,1\}$, with $0$ blank. A machine $M=(Q,q_0,\delta)$ has a finite set of states $Q$, an initial state $q_0\in Q$, and a partial transition function

$$
\delta: Q\times\{0,1\}\rightharpoonup Q\times\{0,1\}\times\{L,R\}.
$$

A configuration is a pair $(q,t)$ with $q\in Q$ and a tape $t:\mathbb Z\to\{0,1\}$ of finite support. The head scans position $0$. If $\delta(q,t(0))=(q',s,L)$, the successor is $(q',t')$ with $t'(1)=s$ and $t'(i+1)=t(i)$ for $i\ne0$. For a right move the corresponding equations are $t'(-1)=s$ and $t'(i-1)=t(i)$ for $i\ne0$. There is no successor when the transition is undefined.

The machine halts on a configuration if no infinite sequence of steps starts there. **Uniform halting** means halting on every configuration, with no restriction to the initial state or to configurations reachable from an initialized tape.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Endrullis, C. Grabmayer and D. Hendriks, [“Complexity of Fractran and Productivity”](https://doi.org/10.1007/978-3-642-02959-2_28), *CADE-22*, LNCS 5663 (2009), 371–387. [Author version, arXiv:0903.4366v3](https://arxiv.org/pdf/0903.4366v3#page=6), Definition 2.3 and the paragraph immediately following it.
