# Minsky counter automata

A *counter automaton* (with $\varepsilon$-transitions and zero testing) is a tuple $\mathcal C = \langle \Sigma, Q, q_I, n, \delta, F \rangle$ where:

- $\Sigma$ is a finite alphabet;
- $Q$ is a finite set of locations, with initial location $q_I \in Q$;
- $n \in \mathbb N$ is the number of counters;
- $\delta \subseteq Q \times (\Sigma \uplus \{\varepsilon\}) \times L \times Q$ is a transition relation over the instruction set $L = \{\mathtt{inc}, \mathtt{dec}, \mathtt{ifz}\} \times \{1, \dots, n\}$;
- $F \subseteq Q$ is a set of accepting locations satisfying $q' \notin F$ whenever $\langle q, \varepsilon, l, q' \rangle \in \delta$.

**States and error-free transitions.** A *state* of $\mathcal C$ is a pair $\langle q, v \rangle$ consisting of a location $q \in Q$ and a counter valuation $v : \{1, \dots, n\} \to \mathbb N$. When $\mathcal C$ is operated as a *Minsky counter automaton* (without errors), a transition $\langle q, v \rangle \xrightarrow{w, l} \langle q', v' \rangle$ holds if and only if $\langle q, w, l, q' \rangle \in \delta$ and $v'$ is obtained from $v$ by executing instruction $l$:

- for $l = \langle \mathtt{inc}, c \rangle$: $v'(c) = v(c) + 1$ and $v'(c') = v(c')$ for all $c' \neq c$;
- for $l = \langle \mathtt{dec}, c \rangle$: $v(c) > 0$, $v'(c) = v(c) - 1$, and $v'(c') = v(c')$ for all $c' \neq c$;
- for $l = \langle \mathtt{ifz}, c \rangle$: $v(c) = 0$ and $v' = v$.

**Runs, acceptance, and languages.** A *run* of a Minsky counter automaton $\mathcal C$ is a nonempty finite or infinite sequence of transitions

$$
\langle q_0, v_0 \rangle \xrightarrow{w_0, l_0} \langle q_1, v_1 \rangle \xrightarrow{w_1, l_1} \cdots
$$

such that $q_0 = q_I$ and $v_0(c) = 0$ for every $c \in \{1, \dots, n\}$. A finite run is *accepting* if its final location belongs to $F$; an infinite run is *accepting* if accepting locations in $F$ occur infinitely often along the run. The automaton $\mathcal C$ *accepts* a finite or infinite word $w'$ over $\Sigma$ if there exists a finite (resp., infinite) accepting run as above whose transition labels concatenate to $w' = w_0 w_1 \cdots$ (dropping $\varepsilon$ labels). Because no $\varepsilon$-transition enters $F$, every finite accepting run produces a nonempty finite word over $\Sigma$ and every infinite accepting run produces an infinite word over $\Sigma$.

Let $\mathrm{L}^{<\omega}(\mathcal C)$ (resp., $\mathrm{L}^\omega(\mathcal C)$) denote the set of all finite (resp., infinite) words over $\Sigma$ accepted by $\mathcal C$. The automaton $\mathcal C$ has *nonempty* finite (resp., infinite) language if $\mathrm{L}^{<\omega}(\mathcal C) \neq \emptyset$ (resp., $\mathrm{L}^\omega(\mathcal C) \neq \emptyset$).

Degenerate cases: if $n = 0$, then $L = \emptyset$ and $\delta = \emptyset$, so $\mathcal C$ has no runs and both languages are empty; similarly, if $\Sigma = \emptyset$ or $F = \emptyset$, no transition can enter $F$ and both languages are empty.

**Decision problem coding.** For complexity and computability statements, Minsky counter automata are taken over finite alphabets $\Sigma \subseteq \mathbb N$ and finite location sets $Q \subseteq \mathbb N$ and encoded by natural numbers (or bitstrings) via a standard coding computable in both directions. The finitary (resp., infinitary) *nonemptiness problem* for Minsky counter automata is the set of codes of automata $\mathcal C$ with $\mathrm{L}^{<\omega}(\mathcal C) \neq \emptyset$ (resp., $\mathrm{L}^\omega(\mathcal C) \neq \emptyset$).

## Remarks

The source fixes no explicit coding of counter automata into natural numbers or bitstrings; the coding paragraph above makes the nonemptiness problems definite predicates on $\mathbb N$ and bitstrings.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.6 (pp. 11–12) and Section 2.7 (p. 14).
