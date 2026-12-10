// The front end's terminal check in a simulation build (geng-lang
// m4-simulation.md §SM19): a simulated program's output goes to the runner,
// never a terminal, so it is uncolored, as node's Terminal says too.
function outputsAreTerminals(succeed, fail) {
  return _GengSim.at(0, function () { succeed(false); }, "Terminal.Color.outputsAreTerminals");
}
