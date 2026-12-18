# The Cain–Malheiro rewriting system

Fix a deterministic Turing machine $\mathcal M=(\Sigma,Q,\delta,q_0,q_a)$. Here $\Sigma$ is the alphabet of nonblank tape symbols and $b\notin\Sigma$ is the blank symbol, so the tape alphabet is $\Sigma\cup\{b\}$; $Q$ is the state set; $\delta$ is the partial transition function; $q_0$ is the initial state; and $q_a$ is the unique halting state.

Each transition of $\mathcal M$ either writes a tape symbol without moving the head or moves the head one cell left or right without writing. Accordingly, $\delta$ is a partial map from $Q\times(\Sigma\cup\{b\})$ to $Q\times(\Sigma\cup\{b,L,R\})$. No transition is defined in the halting state: $\delta$ is undefined on $\{q_a\}\times(\Sigma\cup\{b\})$. The machine stores its initial tape contents in a portion of the tape. Immediately before entering $\mathcal M$'s halting state $q_a$, it erases all tape symbols except those stored initial contents and places the head to the left of the nonblank part of the tape.

A configuration is represented by a word $uqv$, where $u,v\in(\Sigma\cup\{b\})^*$ and $q\in Q$. The state is $q$, and $uv$ records the tape cells that were initially nonblank or have been visited by the head. The head scans the cell represented by the first symbol of $v$, or a blank cell if $v$ is empty; unrecorded cells are blank.

Let $\Sigma'$ be a set in bijection with $\Sigma$ under the map $x\mapsto x'$, extend this map by $b\mapsto b'$, and let

$$
A=\Sigma\cup\Sigma'\cup Q\cup\{b,b',h,h',d,z\},
$$

where these sets are disjoint and $h,h',d,z$ are distinct new marker symbols.

A word over $A$ is a finite sequence of letters of $A$. Let $R$ consist of the following rewriting rules on words in $A^*$, in Groups I–IV below. Here $q_i,q_j\in Q$, $s_i,s_j,s_\ell\in\Sigma$, and $x,y\in\Sigma\cup\{b\}$; $L$ and $R$ in transition values denote left and right head movements.

Group I:

$$
\begin{aligned}
q_i x d&\to d q_j s_\ell &&\text{where }\delta(q_i,x)=(q_j,s_\ell),\\
q_i x d h&\to d^2q_jh &&\text{where }\delta(q_i,x)=(q_j,b),\\
q_i x d y&\to d q_j b y &&\text{where }\delta(q_i,x)=(q_j,b),\\
q_i h d&\to q_j s_\ell h &&\text{where }\delta(q_i,b)=(q_j,s_\ell),\\
q_i h d&\to d q_j h &&\text{where }\delta(q_i,b)=(q_j,b),\\
q_i x d&\to d x' q_j &&\text{where }\delta(q_i,x)=(q_j,R),\\
q_i h d&\to b' q_j h &&\text{where }\delta(q_i,b)=(q_j,R),\\
y' q_i x d&\to d q_j y x &&\text{where }\delta(q_i,x)=(q_j,L),\\
s_\ell' q_i h d&\to d q_j s_\ell h &&\text{where }\delta(q_i,b)=(q_j,L),\\
b' q_i h d&\to d^2q_jh &&\text{where }\delta(q_i,b)=(q_j,L),\\
h' q_i x d&\to h' q_j b x &&\text{where }\delta(q_i,x)=(q_j,L),\\
h' q_i h d&\to d h' q_j h &&\text{where }\delta(q_i,b)=(q_j,L).
\end{aligned}
$$

Group II:

$$
\begin{aligned}
b' q_a&\to d q_a,\\
q_a s_i d&\to d q_a s_i.
\end{aligned}
$$

Group III:

$$
\begin{aligned}
x y d&\to x d y,\\
s_i h d&\to s_i d h,\\
x' d&\to d x',\\
h' d&\to d h'.
\end{aligned}
$$

Group IV:

$$
\begin{aligned}
s_i h z&\to s_i z h,\\
s_i s_j z&\to s_i z s_j,\\
h' q_a s_i z&\to z h' q_0 s_i.
\end{aligned}
$$

For words $U,V\in A^*$, contextual reduction $U\to_R V$ means that $U=P\ell S$ and $V=PrS$ for some words $P,S\in A^*$ and some rule $\ell\to r$ in $R$.

## Depends on

None.

## Proof depends on

None.

## Sources

A. J. Cain and A. Malheiro, *Deciding conjugacy in sylvester monoids and other homogeneous monoids*, International Journal of Algebra and Computation 25, 899–915, 2015, [doi:10.1142/S0218196715500241](https://doi.org/10.1142/S0218196715500241): Section 2.2 and Section 4.2, machine assumptions and Groups I–IV in the proof of Theorem 4.1, in [arXiv:1404.2618v2](https://arxiv.org/abs/1404.2618v2).
