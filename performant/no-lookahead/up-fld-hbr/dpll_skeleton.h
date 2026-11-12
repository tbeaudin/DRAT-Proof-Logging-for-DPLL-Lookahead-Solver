#ifndef DPLL_SKELETON_H
#define DPLL_SKELETON_H

#include "dpll_cli.h"

/* Each logger's main() is just: return dpll_skeleton_main(argc, argv, make_logger); */
int dpll_skeleton_main(int argc, char **argv, MakeLoggerFn make_logger);

#endif
