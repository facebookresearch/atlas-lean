# Comparing a certificate value with a domain value

From `elCmp f` with $R$ holding the
register contents of $u$, $Y$ those of $e$ and both comparison scratch stacks empty, the machine
reaches `el (f || decide (u = e))` within $3|rc(e)| + 4$ steps, with $R$ restored, $Y$ and the
scratch stacks empty, and every other stack except the sink kept.
