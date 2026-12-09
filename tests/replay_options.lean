import RunReplay

/-- The CLI diagnostics compare against the old executable. Check the options delivered to the
executor as well, including the units of the cache budget and worker wait. -/
def report (args : Array String) : IO Unit := do
  match ← RunReplay.parseOptions args with
  | none => IO.println "no replay options"
  | some opts =>
    let b := opts.block
    IO.println s!"state {opts.stateDir}, blocks {opts.blocksDir}, live {b.live}, status '{b.stopFile}'"
    IO.println s!"workers {opts.workerCount}, spin {opts.workerSpinUs}, dispatch {b.dispatch}, program cache {b.programCache}, reward workers {b.rewardWorkers}"
    IO.println s!"fetchers {opts.fetchers}, node {opts.node}, signatures {opts.checkers}, timing {b.timing}"
    IO.println s!"certs aside {opts.certsAside}, check certs {opts.checkCerts}, wake on spool {opts.wake}, leader index {b.leaderIndex}, leader deadline {b.leaderDeadline}"

def main : IO Unit := do
  let args := #["leansol", "replay", "--state", "store", "--blocks", "spool"]
  report args
  report #["leansol", "replay", "--state", "store", "--blocks", "spool", "--live", "--workers", "5", "--dispatch", "7", "--worker-spin-us", "9",
    "--program-cache", "12", "--reward-workers", "6", "--fetchers", "21", "--node", "127.0.0.1:1000", "--signatures", "2", "--timing"]
  -- (the flags that take no value, each followed by another: each must take only its own place)
  report #["leansol", "replay", "--certs-aside", "--wake-on-spool", "--leader-index", "--leader-deadline", "--check-certs", "--state", "store", "--blocks", "spool"]
