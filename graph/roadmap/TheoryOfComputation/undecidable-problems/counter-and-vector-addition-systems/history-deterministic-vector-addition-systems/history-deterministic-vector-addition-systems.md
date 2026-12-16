# History-deterministic vector addition systems

A vector addition system with states reads letters while changing nonnegative counters; it is history-deterministic when its nondeterminism
can be resolved on the fly, choosing each transition from the run so far and the next letter only, without losing any accepted word.

**VASS and their languages.** For $k \ge 1$, a $k$-dimensional *vector addition system with states* ($k$-VASS) $\mathcal{A} = (\Sigma, Q, \Delta, q_0, F)$ has a finite alphabet $\Sigma$, a finite set of states $Q$, transitions
$\Delta \subseteq Q \times (\Sigma \cup \{\varepsilon\}) \times \mathbb{Z}^k \times Q$, an initial state $q_0$ and final states $F$. Configurations are pairs $(q, v) \in Q \times \mathbb{N}^k$, and a transition $(q, a, e, q')$ leads from
$(q, v)$ to $(q', v + e)$ provided $v + e \in \mathbb{N}^k$, reading $a$. A run is accepting if it ends in a final configuration: under the *coverability semantics* any configuration with state in $F$, under
the *reachability semantics* only $(q, \mathbf{0})$ with $q \in F$. The language $L(\mathcal{A})$ is the set of words read by accepting runs from $(q_0, \mathbf{0})$. As an input, a VASS is given by its finite tables with integer effect vectors. $\mathcal{A}$ is *$\varepsilon$-free* if no transition reads $\varepsilon$,
and *deterministic* if it is $\varepsilon$-free and each state and letter allow at most one transition.

**History-determinism.** A *resolver* is a function that, given a finite run and a next letter $a$, returns a transition reading $a$ that can be taken from the last configuration whenever some
transition reading $a$ can be taken from it, and returns no transition otherwise. From a given configuration, choosing one transition per letter, a resolver determines at most one run on each word,
and that run reads the word; it determines none exactly when, after some prefix of the word, it reaches a configuration from which no transition reading the next letter can be taken. The VASS is
*history-deterministic* (HD) if some resolver builds, for every word $w \in L(\mathcal{A})$, an accepting run on $w$ from $(q_0, \mathbf{0})$. A language is *HD-VASS recognizable*, in a given semantics,
if some HD VASS recognizes it. In each semantics, every deterministic VASS is history-deterministic, and some HD-VASS recognizable language is recognized by no deterministic VASS of any dimension.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2: Section 2 (vector addition systems, coverability and reachability semantics, determinism and history-determinism via resolvers), Lemmas 2 and 3 in Section 3.1 (pp. 5–6: a language of a one-dimensional HD VASS that no deterministic VASS of any dimension recognizes, in the coverability and in the reachability semantics respectively) and Section 3.3 (p. 8: the deterministic VASS that make up a finitely sequential VASS are history-deterministic), with the numbering of that version. Section 2 (p. 4) of that version asks a resolver to return a transition for every finite run and next letter; the resolver above, which returns no transition when no transition reading the next letter can be taken, is a change made here, and what such a resolver determines on a word, as well as the history-determinism of every deterministic VASS under this definition, are derived here.
