# Age and excess life of a renewal process

Watch a renewal process at time $t$. The age is the time since the last renewal, the excess is the time until the next one, and their sum is the length of the interval covering $t$. Between two renewals the age increases at unit speed and the excess decreases at unit speed.

## Setting

Let $X_1, X_2, \dots$ be independent, identically distributed random variables with

$$
\mathbb{P}(X_1 > 0) = 1, \qquad 0 < \mu := \mathbb{E}[X_1] < \infty .
$$

Set $S_0 = 0$ and $S_n = X_1 + \dots + X_n$ for $n \ge 1$. For $t \ge 0$ let

$$
N(t) = \max\{ n \ge 0 : S_n \le t \}
$$

be the counting function of the ordinary renewal process described in [Renewal processes](../renewal-processes/renewal-processes.md). The origin is a renewal epoch, and the process is not delayed. By the strong law of large numbers, $S_n \to \infty$ almost surely. Hence $N(t) < \infty$ for every $t \ge 0$ on an event of probability one. All statements below hold on that event. Since $X_1 > 0$ almost surely, $N(0) = 0$.

## Definition

For $t \ge 0$ define:

- the **age** (backward recurrence time)

$$
A(t) = t - S_{N(t)} ,
$$

- the **excess** (residual life, forward recurrence time)

$$
Y(t) = S_{N(t)+1} - t ,
$$

- the **covering interval** length

$$
L(t) = A(t) + Y(t) = S_{N(t)+1} - S_{N(t)} = X_{N(t)+1} .
$$

The definition of $N(t)$ gives $S_{N(t)} \le t < S_{N(t)+1}$. Therefore $A(t) \in [0, t]$, $Y(t) \in (0, \infty)$, and $L(t) > 0$.

## Remarks

**Path behaviour.** On each interval $[S_{n-1}, S_n)$ with $n \ge 1$, we have $N(t) = n-1$. On that interval $A(t) = t - S_{n-1}$ increases with slope $1$ from $0$, $Y(t) = S_n - t$ decreases with slope $-1$ from $X_n$, and $L(t) = X_n$ is constant.

At a renewal epoch $t = S_n$ with $n \ge 1$:

- $A$ jumps down from $X_n$ to $0$;
- $Y$ jumps up from the left limit $0$ to $X_{n+1}$;
- $L$ changes from $X_n$ to $X_{n+1}$, with no jump if the two lengths are equal.

All three processes are right-continuous with left limits. Each is a deterministic function of the sequence $(X_i)$.

## Depends on

- [Renewal processes](../renewal-processes/renewal-processes.md)

## Proof depends on

None.

## Sources

- [Robert Gallager, Discrete Stochastic Processes, MIT 6.262 course notes (2011), Chapter 4 (renewal processes; renewal-reward time averages, residual life, age and duration)](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/resources/mit6_262s11_chap04/)
