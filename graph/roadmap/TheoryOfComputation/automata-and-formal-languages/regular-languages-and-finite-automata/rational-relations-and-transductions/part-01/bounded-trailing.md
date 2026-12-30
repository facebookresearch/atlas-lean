# Bounded trailing of a transducer

An [NFT](finite-valued-transducers.md) $T$ has *bounded trailing* if a single $t\in\mathbb N$ bounds the length
of every output word $v$ in the following pattern of two accepting runs:

$$
\begin{aligned}
q_0 &\xrightarrow{a/uv} q_1 \xrightarrow{b_1/w_1} f_1,\\
q_0 &\xrightarrow{a/u} q_2 \xrightarrow{b_2/vw_2} f_2.
\end{aligned}
$$

The start state is $q_0$, and no finite-valuedness assumption is made. For **all** states $q_1,q_2$, final states $f_1,f_2$, input words
$a,b_1,b_2\in\Sigma^*$ and output words $u,v,w_1,w_2\in\Gamma^*$, the existence of these paths implies $|v|\le t$.
All words may be empty. The runs share the input prefix $a$ but need not share the rest of their input.
What matters is that the output still to come on the second run begins with the entire word $v$ by which the
first run is ahead. A difference of output lengths alone does not specify this pattern.

## Depends on

- [Finite-valued, functional and unambiguous transducers](finite-valued-transducers.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Burjons, Frei and Raszyk (§III, Lemma 10 and the discussion before
Definition 11) obtain this test by restricting the pairs of runs examined for bounded variation. In particular,
bounded variation implies bounded trailing. For the function case see [bounded variation of a partial function](sequential-and-subsequential-functions.md).

## Sources

- E. Burjons, F. Frei and M. Raszyk, *From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata*, LICS 2021, read in [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), §III, Definitions 7 and 11 and Lemma 10.
