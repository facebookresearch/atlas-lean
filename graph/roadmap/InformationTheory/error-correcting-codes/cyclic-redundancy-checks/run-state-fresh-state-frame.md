# End-of-frame decision

A candidate frame read from the fresh state and closed by
`endTok` is accepted exactly when its body has `l + r` bits and zero CRC register, and fails
otherwise; the register and the saturating count are those of the body.
