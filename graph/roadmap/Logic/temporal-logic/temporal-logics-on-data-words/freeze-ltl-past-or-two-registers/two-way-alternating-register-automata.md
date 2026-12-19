# Two-way weak alternating register automata over data words

Let $\Sigma$ be a finite alphabet, $Q$ a finite set of locations, and $n \in \mathbb N$ a number of registers.

**Transition formulas and duals.** Define the set of Boolean tests and the set of transition formulas by

$$
B(\Sigma, n) = \{a, \mathtt{beg}, \mathtt{end}, {\uparrow_r} : a \in \Sigma,\; r \in \{1, \dots, n\}\},
$$

$$
\Delta(\Sigma, Q, n) = \{q \triangleleft \beta \triangleright q',\; {\downarrow_r} q,\; q \wedge q',\; q \vee q',\; \top,\; \bot,\; \mathsf X q,\; \overline{\mathsf X} q,\; \mathsf X^{-1} q,\; \overline{\mathsf X}^{-1} q : \beta \in B(\Sigma, n),\; q, q' \in Q,\; r \in \{1, \dots, n\}\}.
$$

When $n = 0$, the set $\{1, \dots, n\}$ is empty and no ${\uparrow_r}$ or ${\downarrow_r}$ transitions occur. The self-inverse *dual* operation $\varphi \mapsto \overline{\varphi}$ on $\Delta(\Sigma, Q, n)$ is defined by

$$
\begin{aligned}
\overline{q \triangleleft \beta \triangleright q'} &= q \triangleleft \beta \triangleright q', &
\overline{q \wedge q'} &= q \vee q', &
\overline{\mathsf X q} &= \overline{\mathsf X} q, \\
\overline{{\downarrow_r} q} &= {\downarrow_r} q, &
\overline{\top} &= \bot, &
\overline{\mathsf X^{-1} q} &= \overline{\mathsf X}^{-1} q,
\end{aligned}
$$

together with $\overline{q \vee q'} = q \wedge q'$, $\overline{\bot} = \top$, $\overline{\overline{\mathsf X} q} = \mathsf X q$, and $\overline{\overline{\mathsf X}^{-1} q} = \mathsf X^{-1} q$.

**Register automata.** A *(weak two-way alternating) register automaton* is a tuple $\mathcal A = \langle \Sigma, Q, q_I, n, \delta, \rho, \gamma \rangle$ where:

- $\Sigma$ is a finite alphabet;
- $Q$ is a finite set of locations, with initial location $q_I \in Q$;
- $n \in \mathbb N$ is the number of registers;
- $\delta : Q \to \Delta(\Sigma, Q, n)$ is a transition function;
- $\rho : Q \to \mathbb N$ assigns ranks such that $\rho(q') \le \rho(q)$ whenever $q'$ occurs in $\delta(q)$;
- $\gamma : Q \to \mathbb N$ assigns heights such that $\gamma(q') < \gamma(q)$ and $\gamma(q'') < \gamma(q)$ whenever $\delta(q)$ has the form $q' \triangleleft \beta \triangleright q''$, ${\downarrow_r} q'$, $q' \wedge q''$, or $q' \vee q''$.

The automaton $\mathcal A$ is *one-way* if no $\delta(q)$ has the form $q' \triangleleft \mathtt{beg} \triangleright q''$, $\mathsf X^{-1} q'$, or $\overline{\mathsf X}^{-1} q'$; *nondeterministic* if no $\delta(q)$ has the form $q' \wedge q''$; *universal* if no $\delta(q)$ has the form $q' \vee q''$; and *deterministic* if it is both nondeterministic and universal. For $d \in \{1, 2\}$ (indicating one-way when $d = 1$ and unrestricted two-way when $d = 2$) and $C \in \{\mathrm A, \mathrm N, \mathrm U, \mathrm D\}$ (alternating, nondeterministic, universal, deterministic), $d\mathrm{CRA}$ denotes the class of register automata meeting those restrictions, and $d\mathrm{CRA}_n$ denotes its subclass with $n$ registers.

**Acceptance games.** Let $\sigma$ be a finite or infinite [data word](data-words.md) over $\Sigma$. For a position $0 \le i < |\sigma|$ and an $n$-register valuation $v$ (a partial map from $\{1, \dots, n\}$ to $\{j : 0 \le j < |\sigma|\}/{\sim^\sigma}$), extend test satisfaction by $\sigma, i \models_v a \iff \sigma(i) = a$, $\sigma, i \models_v {\uparrow_r} \iff r \in \mathrm{dom}(v) \text{ and } i \in v(r)$, $\sigma, i \models_v \mathtt{beg} \iff i = 0$, and $\sigma, i \models_v \mathtt{end} \iff i + 1 = |\sigma|$ (so $\mathtt{end}$ is always false on an infinite data word, where $|\sigma| = \omega$). The *acceptance game* of $\mathcal A$ over $\sigma$ is the [weak game](weak-games-and-consistent-signature-assignments.md) $G_{\mathcal A, \sigma} = \langle P, P_1, P_2, \to, \rho \rangle$ defined as follows:

- $P$ is the set of all triples $\langle i, q, v \rangle$ with $0 \le i < |\sigma|$, $q \in Q$, and $v$ an $n$-register valuation for $\sigma$;
- $\rho(\langle i, q, v \rangle) = \rho(q)$ (which is non-increasing along $\to$ by the rank condition on $\mathcal A$);
- the successor set and player ownership of $\langle i, q, v \rangle$ are determined by $\delta(q)$ (with ownership of states having a unique successor chosen arbitrarily, since it does not affect strategies or winning):
  - if $\delta(q) = q' \triangleleft \beta \triangleright q''$: unique successor $\langle i, q', v \rangle$ when $\sigma, i \models_v \beta$, and $\langle i, q'', v \rangle$ otherwise;
  - if $\delta(q) = {\downarrow_r} q'$: unique successor $\langle i, q', v[r \mapsto [i]_{\sim^\sigma}] \rangle$;
  - if $\delta(q) = q' \wedge q''$: owned by player $2$, successors $\{\langle i, q', v \rangle, \langle i, q'', v \rangle\}$;
  - if $\delta(q) = q' \vee q''$: owned by player $1$, successors $\{\langle i, q', v \rangle, \langle i, q'', v \rangle\}$;
  - if $\delta(q) = \top$: owned by player $2$, no successors;
  - if $\delta(q) = \bot$: owned by player $1$, no successors;
  - if $\delta(q) = \mathsf X q'$: if $i + 1 < |\sigma|$, unique successor $\langle i + 1, q', v \rangle$; if $i + 1 = |\sigma|$, owned by player $1$ with no successors;
  - if $\delta(q) = \overline{\mathsf X} q'$: if $i + 1 < |\sigma|$, unique successor $\langle i + 1, q', v \rangle$; if $i + 1 = |\sigma|$, owned by player $2$ with no successors;
  - if $\delta(q) = \mathsf X^{-1} q'$: if $i > 0$, unique successor $\langle i - 1, q', v \rangle$; if $i = 0$, owned by player $1$ with no successors;
  - if $\delta(q) = \overline{\mathsf X}^{-1} q'$: if $i > 0$, unique successor $\langle i - 1, q', v \rangle$; if $i = 0$, owned by player $2$ with no successors.

**Runs, languages, and nonemptiness.** A *run* of $\mathcal A$ over $\sigma$ is a strategy for player $1$ in $G_{\mathcal A, \sigma}$ from the initial state $\langle 0, q_I, \emptyset \rangle$; it is *accepting* if it is winning, and $\mathcal A$ *accepts* $\sigma$ if $\mathcal A$ has an accepting run over $\sigma$. Write $\mathrm{L}^{<\omega}(\mathcal A)$ (resp., $\mathrm{L}^\omega(\mathcal A)$) for the collection of finite (resp., infinite) data words over $\Sigma$ that $\mathcal A$ accepts. The automaton $\mathcal A$ has *nonempty* finite (resp., infinite) language if $\mathrm{L}^{<\omega}(\mathcal A) \neq \emptyset$ (resp., $\mathrm{L}^\omega(\mathcal A) \neq \emptyset$). If $\Sigma = \emptyset$, both languages are empty.

**Decision problem coding.** For complexity and computability statements on a class $\mathcal K = d\mathrm{CRA}$ or $d\mathrm{CRA}_n$, automata are taken over finite alphabets $\Sigma \subseteq \mathbb N$ and finite location sets $Q \subseteq \mathbb N$ and encoded by natural numbers (or bitstrings) via a standard coding computable in both directions. The finitary (resp., infinitary) *nonemptiness problem* for $\mathcal K$ is the set of codes of automata $\mathcal A \in \mathcal K$ with $\mathrm{L}^{<\omega}(\mathcal A) \neq \emptyset$ (resp., $\mathrm{L}^\omega(\mathcal A) \neq \emptyset$).

## Remarks

The source fixes no explicit coding of register automata into natural numbers or bitstrings; the coding paragraph above makes the nonemptiness problems definite predicates on $\mathbb N$ and bitstrings.

The source's claims beyond the statement above. In contrast to the earlier register-automaton models of Kaminski and Francez (1994) (not read; unverified), Sakamoto and Ikeda (2000) (not read; unverified), and Neven, Schwentick, and Vianu (2004) (not read; unverified), distinct registers here may hold the same datum simultaneously, and the automaton is not required to retain the datum read at the preceding step (Remark 2.5, p. 7).

## Depends on

- [Data words](data-words.md)
- [Weak games and consistent signature assignments](weak-games-and-consistent-signature-assignments.md)

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 2.5, including Remark 2.5 and Figure 2 (pp. 7–9), and Section 2.7 (p. 14).
