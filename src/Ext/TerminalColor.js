// Whether both of the front end's output streams are terminals: color is for
// a terminal, and a report goes to standard error, so a terminal on standard
// output alone (stderr to a file) is not enough (geng-lang releasing.md RL20,
// row 12; compiler-node#20). node's Terminal answers for stdout and stdin.
function outputsAreTerminals(succeed, fail) {
  succeed(Boolean(process.stdout.isTTY && process.stderr.isTTY));
}
