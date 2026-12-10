# Computing the updated entries from the eligible indices

If `s` enumerates exactly the
indices satisfying rules (a) or (b) for the incoming positive priority, the largest element of
`s` receives the priority, smaller entries become zero, and larger entries are unchanged.
An empty `s` leaves every entry unchanged. Parity is computed by the remainder modulo two.
