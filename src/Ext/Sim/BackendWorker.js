// The backend's worker thread in a simulation build (geng-lang
// m4-simulation.md §SM19). A worker is this program started again, and a
// simulation is one program on the engine, so none is started: the thread is
// always the main one, and asking for a worker fails with why, which the
// front end reports as the backend having stopped. The C and BEAM backends and
// the formatter are not simulated.
function request(succeed, fail) {
  return _GengSim.at(0, function () { succeed(""); }, "BackendWorker.request");
}

function answer(text, succeed, fail) {
  return _GengSim.at(0, function () { succeed({}); }, "BackendWorker.answer");
}

function run(stackMb, text, succeed, fail) {
  return _GengSim.at(0, function () {
    fail("a simulation starts no worker threads");
  }, "BackendWorker.run fails");
}
