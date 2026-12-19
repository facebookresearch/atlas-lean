# Two-way finite transducers

A two-way finite transducer reads its input, framed by two end-markers, with a head that moves one position left or right at each step, and emits a word at each step; its accepting runs end on the right end-marker, and it defines the relation between each input and the outputs of its accepting runs.

Let $\Sigma$ be a finite alphabet and $\triangleright$, $\triangleleft$ two symbols outside $\Sigma$, the left and right end-markers. A (nondeterministic) *two-way finite transducer* (2FT) over $\Sigma$ is a tuple $T = (Q, q_0, F, \delta)$ of a finite set $Q$ of states, an initial state $q_0 \in Q$, a set $F \subseteq Q$ of final states and a finite transition relation

$$
\delta \subseteq Q \times (\Sigma \cup \{\triangleright, \triangleleft\}) \times \{-1, 1\} \times Q \times \Sigma^*
$$

that contains no transition $(p, \triangleright, -1, q, u)$ and no transition $(p, \triangleleft, 1, q, u)$, and in which every transition $(p, a, d, q, u)$ with $a \in \{\triangleright, \triangleleft\}$ has output $u = \varepsilon$. A transition $(p, a, d, q, u)$ reads $a$ in state $p$, moves the head by $d$, enters $q$ and emits $u$.

For a word $w = a_1 \cdots a_n \in \Sigma^*$ put $a_0 = \triangleright$ and $a_{n+1} = \triangleleft$. A *run* of $T$ on $w$ is a sequence of states and positions $(p_0, i_0), \dots, (p_m, i_m)$, with $i_j \in \{0, \dots, n+1\}$, $p_0 = q_0$ and $i_0 = 0$, together with transitions $(p_j, a_{i_j}, d_j, p_{j+1}, u_j) \in \delta$ and $i_{j+1} = i_j + d_j$ for $j = 0, \dots, m-1$. The run is *accepting* if $i_m = n + 1$ and $p_m \in F$, and its *output* is then $u_0 u_1 \cdots u_{m-1}$. A word $w'$ is an *output of $T$ on $w$* if some accepting run of $T$ on $w$ has output $w'$, and the *transduction defined by $T$* is the relation

$$
\mathcal{T}(T) = \{(w, w') \in \Sigma^* \times \Sigma^* : w' \text{ is an output of } T \text{ on } w\}.
$$

Input and output words are over the same alphabet $\Sigma$. A run is accepting as soon as it ends on the right end-marker in a final state; it is not required to halt there. The end-markers are read like letters but produce no output, and every step moves the head, which never stays in place. These are the conventions of [two-way automata with end-markers](../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/two-way-automata-with-end-markers-to-one-way-automata.md), which differ from those of [finite two-way nondeterministic automata accept regular languages](../../automata-and-formal-languages/regular-languages-and-finite-automata/two-way-finite-automata/language-is-regular-2.md) in the ways stated there. They also differ from the two-way generalized sequential machines of [two-way transducers and MSO-definable string transductions](../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/two-way-transducers-and-mso-transductions.md): those have separate input and output alphabets, a head move may also be $0$ (staying in place), output may be written while reading an end-marker, and a computation accepts when it enters the single final state, from which no instruction starts, wherever the head then is.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "Example 4.4. We give an example of 2FT for the function $f(w) = ww^R$." (Section 4.1, Example 4.4, which lists its three states and transitions.)

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Definition 2.3 (finite transducers), Definition 4.1 (the syntactic constraints of two-way automata), Definition 4.3 with the definition of runs, outputs and transductions after it, and Example 4.4.
- J. Engelfriet and H. J. Hoogeboom, "MSO definable string transductions and two-way finite-state transducers", *ACM Transactions on Computational Logic* 2(2), 2001; technical report version arXiv:cs/9906007v1, <https://arxiv.org/abs/cs/9906007v1>: Section 2 (the generic two-way machine $M = (Q, \Sigma_1, \Sigma_2, \delta, q_{in}, q_f)$, its end-markers and acceptance in $q_f$, and the basic 2gsm with moves in $\{-1, 0, +1\}$), for the comparison above.
