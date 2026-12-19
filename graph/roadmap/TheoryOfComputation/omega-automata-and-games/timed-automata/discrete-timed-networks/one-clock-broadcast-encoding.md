# Word projection in the one-clock broadcast encoding

Lemma 4.4 constructs a timed template from a finite rendezvous-broadcast template $P$ with state propositions $AP$. Its target is the **mixed-arity** timed model: it keeps the original rendezvous actions, guarded by $c=0$ with no reset, and replaces every broadcast edge by an internal action of arity one guarded by $c=1$ that resets the single clock $c$. The observable clock predicates are $c=0$ and $c=1$.

Starting with all clocks zero, the source simulates a symmetric broadcast by one global tick followed by one internal reset per copy. The reverse simulation follows the observed process. A copy that misses its reset before the next tick cannot take a guarded move thereafter. The paper also describes applying the construction to separate controller and worker templates.

The word comparison keeps precisely the letters containing $c=0$, then restricts each retained letter to $AP$. An expansion should specify the image of finite local words under this projection, including prefixes ending during the simulation of a broadcast. Compare these words with the labels of positive-length RB paths in Proposition 5.9(1). Treat separately the infinite local words with infinitely many retained letters and those with only finitely many.

## Depends on

- [Rendezvous networks with symmetric broadcast](symmetric-broadcast.md)
- [Discrete timed networks with rendezvous](timed-network.md)
- [Local execution words of network processes](local-execution-words.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, “Parameterized Model-checking of Discrete-Timed Networks and Symmetric-Broadcast Systems”, *Logical Methods in Computer Science* 21(2), article 27 (2025), [journal version](https://doi.org/10.46298/LMCS-21%282%3A27%292025), [arXiv:2310.02466v4](https://arxiv.org/abs/2310.02466v4), §2.1 (subsequence and alphabet restriction), §3.2 (one-process rendezvous), and Lemma 4.4 with its proof, pp. 27:22–24; §4, “Timed Networks with a Controller”, p. 27:24; Proposition 5.9(1) (the finite RB execution language).
