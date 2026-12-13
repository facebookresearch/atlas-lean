# Halting of a Turing machine from the blank tape

Let $T = (\Lambda, S, \Delta)$ be a [Turing machine with a start state and an end state](turing-machines-with-an-end-state.md), with distinguished symbol $\alpha_0$, start state $s_0$ and end state $s_{\mathit{end}}$. A *configuration* of $T$ is a triple $(\tau, s, h)$ of a tape $\tau : \mathbb Z \to \Lambda$, a state $s \in S$ and a head position $h \in \mathbb Z$. Its *successor* is $(\tau', \Delta_2(\tau(h), s), h + d)$, where $\tau'(h) = \Delta_1(\tau(h), s)$, $\tau'(n) = \tau(n)$ for $n \ne h$, and $d = -1$, $0$ or $1$ as $\Delta_3(\tau(h), s)$ is $\mathit{left}$, $\mathit{remain}$ or $\mathit{right}$. The *run* of $T$ is the sequence of configurations $c_0, c_1, c_2, \dots$ in which $c_0$ consists of the tape with $\alpha_0$ at every position, the state $s_0$ and the head position $0$, and each $c_{m+1}$ is the successor of $c_m$; the state of $c_m$ is the state of $T$ at time $m$. The machine $T$ *halts* if its state at some time $m \in \mathbb N$ is $s_{\mathit{end}}$.

The page assumes the configurations and their successors as above, the head starting at position $0$, and $\mathit{left}$ decreasing the head position.

## Remarks

The source defines: "**Definition 6.** A Turing machine $T$ halts if, when starting in state $s_0$ with a tape that contains only the symbol $\alpha_0$, the system reaches the state $s_{\mathit{end}}$." and describes the run: "The Turing machines that we consider are deterministic, so the execution of a machine $T$ on a tape that only contains $\alpha_0$ happens in exactly one way. We call this the run of $T$. One straightforward way to represent this run of $T$ is to consider it as a function $\mathit{run}^T : \mathbb Z \times \mathbb N \to \Lambda \times S \times \{0, 1\}$, where $\mathit{run}^T(n, m) = (\alpha, s, x)$ means that at time $m$, the symbol in position $n$ on the tape is $\alpha$, the machine is in state $s$ and the read/write head is at position $n$ if and only if $x = 1$." (Section 3, p. 376). It writes "We assume that the reader is familiar with the basic ideas of a Turing machine" (Section 3, p. 376) and does not spell out a step. Its proof of Lemma 1 uses "$\mathit{run}^T(0, 0) = (\alpha_0, s_0, 1)$" (p. 378), so the head starts at position $0$, and reads the positions with $\mathit{left}$ decreasing: "$V(\mathit{lpos}) = \{(n, m) \mid \exists n' > n : \mathit{run}^T_3(n', m) = 1\}$ … (In other words, $\mathit{lpos}$ holds if you are to the left of $\mathit{pos}$ and $\mathit{rpos}$ holds if you are to the right of $\mathit{pos}$.)" (p. 378). The page adds the configurations and their successors, the starting position and the direction of $\mathit{left}$.

## Depends on

- [Turing machines with a start state and an end state](turing-machines-with-an-end-state.md)

## Proof depends on

None.

## Sources

- L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", in J. Lang (ed.), *Proceedings of the Sixteenth Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2017)*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, <https://doi.org/10.4204/EPTCS.251.27>; read in the published version as distributed on arXiv (arXiv:1707.08754v1, <https://arxiv.org/abs/1707.08754v1>), whose page numbers are used: Section 3, Definition 6 and the text around it, p. 376; Section 4, the proof of Lemma 1, p. 378.
