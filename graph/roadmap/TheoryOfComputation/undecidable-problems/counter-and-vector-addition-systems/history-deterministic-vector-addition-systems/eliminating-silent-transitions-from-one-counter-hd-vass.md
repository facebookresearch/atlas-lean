# Eliminating silent transitions from history-deterministic one-counter VASS

Under coverability acceptance, history-deterministic one-counter VASS with
silent transitions and those without silent transitions recognize exactly the
same languages of finite words.

In the silent-step convention used in the proof, the resolver responding to
an input letter $a$ may choose an enabled $a$-transition followed by a finite
sequence of enabled $\varepsilon$-transitions. These silent moves read no new
letter: the choice uses the run so far and $a$, not the next input letter.
The resolved run must accept every word in the language. In the
$\varepsilon$-free system a response is just the single letter transition.

## Depends on

- [History-deterministic VASS and their acceptance semantics](history-deterministic-vector-addition-systems.md)

## Proof depends on

No additional proof prerequisites.

## Sources

- Sougata Bose, David Purser and Patrick Totzke, [“History-Deterministic Vector Addition Systems”](https://doi.org/10.4230/LIPIcs.CONCUR.2023.18), CONCUR 2023, LIPIcs 279, article 18, §3.2, Lemma 6, p. 18:8; [the authors’ full version](https://arxiv.org/abs/2305.01981v2), Appendix B.1, p. 19 (proof of Lemma 6, in particular the resolver response to a letter).
