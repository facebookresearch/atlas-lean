# Synthesis Semantics

The semantics of the synthesis setting over a set $\mathcal D$ of data with a distinguished
datum $d_0$, the input labels $\Sigma_i = \{0, \dots, i-1\}$ and the output labels
$\Sigma_o = \{0, \dots, o-1\}$. It consists of:

- satisfaction of a test by a register valuation $\tau$ and a datum $d$: $\top$ always holds,
  $\bot$ never does, $j^=$ holds when $\tau(j) = d$, $j^{\neq}$ when $\tau(j) \neq d$, and
  negation, conjunction and disjunction are read as usual;
- the update of $\tau$ that stores $d$ in a set $A$ of registers: register $j$ then holds $d$ if
  $j \in A$, and $\tau(j)$ otherwise;
- the runs of a register automaton on a data word $(\sigma_1, d_1)(\sigma_2, d_2)\cdots$:
  infinite sequences of configurations $(q_k, \tau_k)$ that start from the initial state with
  every register holding $d_0$, such that for every $k$ some transition
  $(q_k, \sigma_{k+1}, \phi, A, q_{k+1})$ has $\tau_k, d_{k+1} \models \phi$, and $\tau_{k+1}$
  is $\tau_k$ with $d_{k+1}$ stored in $A$;
- acceptance of a run: the largest priority of a state seen infinitely often along it is even;
- the nondeterministic language of an automaton, the data words with some accepting run, and
  its universal language, the data words all of whose runs are accepting;
- determinism: two distinct transitions with the same source state and label never have tests
  that hold for the same valuation and datum;
- the language of a specification: the relational words whose interleaving is in the
  nondeterministic or the universal language of its automaton, as its reading says;
- the configurations of a register transducer on an input data word: they start from the
  initial state with every register holding $d_0$, and on the $k$-th input $(\sigma, d)$ the
  transducer takes the action that its transition function gives for the current state,
  $\sigma$ and the equality profile of $d$, stores $d$ in the action's registers and moves to the
  action's target state;
- the output function of a transducer: on the $k$-th input it outputs the action's label with
  the content of the action's output register after $d$ is stored;
- the behavior of an implementation $f$: the relational words that pair an input word $w$ with
  $f(w)$, position by position;
- realization: $f$ realizes a specification language $S$ when its behavior is included in $S$;
- $\mathrm{RT}[k]$, the output functions of the transducers with at most $k$ registers, and
  $\mathrm{RT} = \bigcup_k \mathrm{RT}[k]$; different transducers may define the same function;
- the realizability problem $\mathrm{Real}(\mathcal S, \mathcal I)$: for a specification $s$ in a
  class $\mathcal S$, it holds when some causal implementation in $\mathcal I$ realizes the language
  of $s$.
