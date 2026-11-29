"""Run registered nested refinements with shared Gaussian sampling and sufficient statistics."""
import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack
from pathlib import Path

from n3_step_stream import one_seed, setup


def main(folder,library,workers):
    tasks=((m,seed,(1/512,1/1024) if seed<200 else (1/512,),('1+cos',),65536,1e-10,0)
           for seed in range(196,204) for m in (2**27,2**29,2**31))
    with ExitStack() as context:
        outputs={h:context.enter_context((folder/f'n3-width-2b-h{h}.csv').open('x',newline=''))
                 for h in (512,1024)}
        pool=context.enter_context(ProcessPoolExecutor(workers,initializer=setup,initargs=(library,)))
        writers={}
        for group in pool.map(one_seed,tasks):
            for row in group:
                denominator=round(1/row['step'])
                if denominator not in writers:
                    writers[denominator]=csv.DictWriter(outputs[denominator],fieldnames=row)
                    writers[denominator].writeheader()
                writers[denominator].writerow(row)
            for fp in outputs.values():
                fp.flush()


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--folder',type=Path,default=Path('results-next'))
    parser.add_argument('--library',type=Path,required=True)
    parser.add_argument('--workers',type=int,default=4)
    args=parser.parse_args()
    main(args.folder,args.library,args.workers)
