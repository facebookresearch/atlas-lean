# Probabilistic Büchi automata

Probabilistic automata over infinite words with Büchi acceptance, read under positive, almost-sure or threshold semantics, and decision problems about the languages they define.

- [Regularity of probabilistic weak automata is undecidable](regularity-of-probabilistic-weak-automata.md)

## Run and word semantics

A word fixes the letters; the automaton supplies the probability distribution on runs. Büchi acceptance asks for infinitely many visits to good states, while co-Büchi acceptance asks that the run eventually stay in them. With binary weights these are the limsup and liminf objectives, respectively.

- [Run measure of a probabilistic automaton on an infinite word](probabilistic-run-measure.md)
- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)
- [Limsup and liminf word values of a probabilistic weighted automaton](probabilistic-limsup-and-liminf-values.md)
- [Büchi and co-Büchi acceptance as binary weights](buchi-and-co-buchi-as-binary-weights.md)

## Boolean lower bounds

- [Emptiness of positive probabilistic Büchi automata is undecidable](positive-buchi-emptiness.md)
- [Rabin and Streett constructions for positive Büchi complementation](rabin-streett-complementation-steps.md)
- [Effective complementation of a positive probabilistic Büchi language](effective-positive-buchi-complementation.md)
- [Universality of positive probabilistic Büchi automata is undecidable](positive-buchi-universality.md)
- [Positive Büchi and almost-sure co-Büchi are dual on a total automaton](buchi-co-buchi-probability-duality.md)
- [Emptiness of almost-sure probabilistic co-Büchi automata is undecidable](almost-sure-co-buchi-emptiness.md)

## Quantitative decision problems

Given a rational threshold, quantitative emptiness asks whether **some** word has value at least the threshold, and universality asks whether **every** word does. Both questions are undecidable for positive limsup and for almost-sure liminf. In contrast, Chatterjee, Doyen and Henzinger show that emptiness for almost-sure limsup and universality for positive liminf are decidable.

- [Quantitative emptiness of positive limsup automata is undecidable](positive-limsup-emptiness.md)
- [Quantitative universality of positive limsup automata is undecidable](positive-limsup-universality.md)
- [Quantitative emptiness of almost-sure liminf automata is undecidable](almost-sure-liminf-emptiness.md)
- [Quantitative universality of almost-sure liminf automata is undecidable](almost-sure-liminf-universality.md)

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), *CONCUR 2009*, LNCS 5710, pp. 244–258, §§2 and 5, Theorems 8 and 9. In [arXiv:0909.1647v1](https://arxiv.org/abs/0909.1647v1) the three cases of positive limsup emptiness, almost-sure liminf emptiness and positive limsup universality appear in Theorems 7 (first clause) and 10; the contrasting decidability cases are Theorem 8.
