# Deterministic $[a, b]$-protocol

An *$[a, b]$-protocol* is a deterministic two-party communication protocol, with Alice holding $x \in X$ and Bob holding $y \in Y$, in which, on every input pair, Alice sends at most $a$ bits and Bob sends at most $b$ bits. A public-coin protocol is an $[a, b]$-protocol if it is one for every shared random string.

## Context

For $f : X \times Y \to \{0, 1\}$, a rectangle $A \times B$ with $A \subseteq X$, $B \subseteq Y$ is a [`1`-rectangle of a Boolean function](is-one-rectangle.md) if $f \equiv 1$ on it.

## Sources

- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, Avi Wigderson, "On Data Structures and Asymmetric Communication Complexity", Journal of Computer and System Sciences 57(1) (1998).
