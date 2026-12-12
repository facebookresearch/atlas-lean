# The two-label Gaussian replacement estimate

For all large dimensions $d$, take a finite message whose entropy is at most $d^2$ nats and $\lfloor d/8\rfloor$ standard Gaussian rows that are independent of a uniform unit signal but may be coupled with the message. Appending independent rows up to width $\lfloor d/2\rfloor$ gives the actual array. Replacing the whole array by a fresh independent Gaussian array of the same width increases the conditional information between the signal and the message, given the rows and their exact labels, by at most a constant times $d$. The [critical-width bound](../critical-width-gaussian-row-replacement/critical-width-gaussian-row-information-bound.md) starts instead from $\lfloor d/10\rfloor$ rows and a countable message, with a different row budget; it is not the same statement.

- [Two-label Gaussian row replacement bound](two-label-row-replacement-bound.md)
