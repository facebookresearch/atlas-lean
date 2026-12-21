# Labelled affine vector addition systems with states

A labelled affine vector addition system with states (LAVASS) is a finite-state controller with counters over the natural numbers, whose transitions read sets of letters and update every counter by an affine function; its language is the set of words read along runs that end in a final control state with final counter values satisfying a Presburger formula.

An LAVASS is a tuple $V = \langle Q, d, \Sigma, \Delta, \lambda, q_0, F, \Phi \rangle$ where

- $Q$ is a finite set of control states and $d \ge 0$ is the dimension;
- $\Sigma$ is a finite alphabet and $\Delta \subseteq Q \times \mathcal{P}(\Sigma) \times Q$ is a finite set of transitions;
- $\lambda : \Delta \to \mathrm{Ops}^d$ is the update function, where $\mathrm{Ops} \subseteq \mathbb{Z}[x]$ is the set of affine functions $x \mapsto ax + b$ over one variable;
- $q_0 \in Q$ is the initial control state and $F \subseteq Q$ the set of final control states;
- $\Phi(x_1, \dots, x_d)$ is a quantifier-free formula of Presburger arithmetic, and $[\![\Phi]\!] \subseteq \mathbb{N}^d$ is the set of the final counter values it defines.

The configurations are $C(V) = Q \times \mathbb{N}^d$, the initial configuration is $c_0 = (q_0, 0, \dots, 0)$, and the final configurations are $C_f(V) = \{(q_f, \boldsymbol{v}) : q_f \in F,\ \boldsymbol{v} \in [\![\Phi]\!]\}$. For a letter $a$, $c \xrightarrow{a} c'$ holds for $c = (q, m_1, \dots, m_d)$ and $c' = (q', m_1', \dots, m_d')$ if and only if there is a transition $t = (q, A, q') \in \Delta$ with $a \in A$ and $\lambda(t) = (f_1, \dots, f_d)$ such that $m_i' = f_i(m_i)$ for all $i$; since $c' \in C(V)$, every new counter value is non-negative. This is extended to words $w = a_1 \cdots a_n$ by $c \xrightarrow{w} c'$ if $c \xrightarrow{a_1} c_1 \xrightarrow{a_2} \cdots \xrightarrow{a_n} c'$ for some configurations $c_1, \dots, c_{n-1}$. The *language* of $V$ is

$$
L(V) = \{w \in \Sigma^* : c_0 \xrightarrow{w} c_f \text{ for some } c_f \in C_f(V)\},
$$

and the *non-emptiness problem* asks whether $L(V) \ne \emptyset$. For $d = 0$ an LAVASS is a nondeterministic finite automaton.

*Size.* With $\|\lambda\| = \max\{|a| + |b| : \lambda(t) = (f_1, \dots, f_d),\ f_i = ax + b,\ 1 \le i \le d,\ t \in \Delta\}$, the size of $V$ is

$$
|V| = |Q| + |\Delta| \cdot (d + 1) \cdot \log(\|\lambda\| + 1) + |\Phi|.
$$


*Where this differs from the usual definitions.* In a vector addition system with states the counters are updated by adding integer vectors; here each counter is updated by an arbitrary affine function $x \mapsto ax + b$, as in an affine VASS. The transitions carry sets of letters, so the system reads words, and the final counter values are given by a Presburger formula $\Phi$ instead of one fixed vector.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Draghici, Haase and Manea write: "Affine VASS are a powerful class of infinite state systems, and even in the presence of only two counters and $\Phi(x_1, x_2) \equiv x_1 = x_2$, the emptiness problem is undecidable [12]." (Section 2.4), where their reference [12] is a doctoral thesis. The source does not reprove this.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Section 2.4, the definition of an LAVASS, its configurations, size and language, and the non-emptiness problem.
