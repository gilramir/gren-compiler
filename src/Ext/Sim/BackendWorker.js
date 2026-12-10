// The backend's worker thread in a simulation build (geng-lang
// m4-simulation.md §SM19, §SM23). A worker is this program started again, and
// a simulation is one program on the engine, so none is started: the thread
// is always the main one, and a request is served on it instead. `main` gives
// the function a worker runs (`inProcess`), and each request `run` makes is
// emitted to it as an event of its own and answered when it ends. The
// runner's thread has the worker's stack. A run that never gave the function
// fails the request with why, which the front end reports as the backend
// having stopped.
var simServer = null;
var simServed = new Map();
var simServedCount = 0;

function request(succeed, fail) {
  return _GengSim.at(0, function () { succeed(""); }, "BackendWorker.request");
}

function answer(text, succeed, fail) {
  return _GengSim.at(0, function () { succeed({}); }, "BackendWorker.answer");
}

function inProcess(requests, make, succeed, fail) {
  simServer = { requests: requests, make: make };
  succeed(true);
}

function servedAnswer(id, text, succeed, fail) {
  var waiting = simServed.get(id);
  if (waiting !== undefined) {
    simServed.delete(id);
    _GengSim.at(0, function () { waiting(text); }, "BackendWorker.run answers");
  }
  succeed({});
}

function run(stackMb, text, succeed, fail) {
  if (simServer === null) {
    return _GengSim.at(0, function () {
      fail("a simulation starts no worker threads, and this one serves no requests on its own");
    }, "BackendWorker.run fails");
  }
  var id = ++simServedCount;
  simServed.set(id, succeed);
  var server = simServer;
  return _GengSim.at(0, function () {
    server.requests.emit(server.make(id, text));
  }, "BackendWorker.run is served on this thread");
}
